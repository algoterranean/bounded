#!/usr/bin/env python3
"""E783 selected-order replay control; event logs are NOT native histories."""
from pathlib import Path
import hashlib,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,V
A=cnf([[1]]); B=cnf([[-1]]); C=cnf([[2]]); D=cnf([])
good={A:"1",B:"0",C:"01",D:""}
bad={A:"0",B:"1",C:"00",D:"1"}
names={A:"A",B:"B",C:"C",D:"D"}
class Demand(Exception): pass
class Reply:
    def __init__(self,key,w=None,history=None):
        self.key=key; self.w=w; self.history=history
    def yes(self): return self.w is not None
    def true_positive_history(self,policy):
        if not self.yes(): return False
        if self.history is None:
            if policy=="demand": raise Demand(self.key)
            raise AssertionError("missing real positive record in first policy")
        # Inspect literal actual high-level replay log, not a compact label only.
        assert self.history[-1]==("terminal",self.key,self.w)
        assert any(e[:2]==("match",self.key) and e[2] for e in self.history)
        return True

def term(j,H,policy):
    if j==0:return A,bad[A]
    if j==1:
        key=C if H[0].true_positive_history(policy) else B
        return key,good[key]
    if j==2:
        return A,good[A] if H[1].true_positive_history(policy) else bad[A]
    return D,good[D] if H[0].true_positive_history(policy) else bad[D]

def probe(raw,key):
    # Compare actual bits and required end sentinel; no scan beyond candidate+1.
    i=0
    while i<min(len(raw),len(key)) and raw[i]==key[i]:i+=1
    return raw==key,i+1

def run(raw,policy,h):
    # Fixed high-level algorithm; nonmatching comparison does not affect data.
    ledger={}; records={}; log=[]; passes=0; done=False; events=[]
    def real_materialize(key):
        assert key in ledger and key not in records and len(records)<h
        # The actual run on key halts at original insertion, before its own replay.
        actual=run(key,policy,h)
        assert actual["label"] and actual["word"]==ledger[key]
        assert V(key,actual["word"])
        literal=actual["history"]
        records[key]=literal
        log.append(("materialize",key,hashlib.sha256(repr(literal).encode()).hexdigest()))
        events.append((names[key],len(literal),passes))
    while not done:
        passes+=1;log.append(("pass",passes)); H=[];restart=False
        assert passes<20
        try:
            for j in range(4):
                F,a=term(j,H,policy);log.append(("candidate",j,F,a))
                if V(F,a) and F not in ledger:
                    ledger[F]=a;log.append(("insert",F,a))
                    same,cost=probe(raw,F);log.append(("match",F,same,cost))
                    if same:
                        log.append(("terminal",F,a))
                        return dict(label=True,word=a,history=tuple(log),ledger=ledger,records=records,events=events,passes=passes)
                    if policy=="first" and len(records)<h:
                        real_materialize(F)
                    restart=True;break
                H.append(Reply(F,ledger.get(F),records.get(F)))
        except Demand as e:
            key=e.args[0]
            assert policy=="demand" and len(records)<h
            real_materialize(key);restart=True
        if not restart:
            assert len(H)==4
            done=True
    log.append(("reject",raw))
    return dict(label=False,word="",history=tuple(log),ledger=ledger,records=records,events=events,passes=passes)

nonmember="0"*500
for policy in ("first","demand"):
    driver=run(nonmember,policy,4)
    assert not driver["label"] and set(driver["ledger"])=={A,B,C,D}
    # Fresh independent runs must exactly reproduce prior stored literal logs,
    # not just return same YES label. Their comparison outcomes/times can differ
    # from driver's earlier nonmatches but influence no abstract closure data.
    for K,H in driver["records"].items():
        actual=run(K,policy,4)
        assert actual["history"]==H
        assert actual["label"] and V(K,actual["word"])
    assert all(len(H)<len(driver["history"]) for H in driver["records"].values())
    for K,w in driver["ledger"].items():
        actual=run(K,policy,4)
        assert actual["label"] and actual["word"]==w
    print("E783",policy,"insertion order",[names[K] for K in driver["ledger"]],
          "materialize order/length/pass",driver["events"],"passes",driver["passes"],
          "independent earliest-history matches",len(driver["records"]),"PASS")
