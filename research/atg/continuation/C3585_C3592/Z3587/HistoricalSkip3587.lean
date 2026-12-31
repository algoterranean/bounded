import SkipGroup3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- Exact original Full BFS ordinals for block mode, indexed left=1..36.
def blockPlanIds3587:List (List Nat):=[[2178,2181,2184,2187,2190,2193,2196,2199],[2154,2157,2160,2163,2166,2169,2172,2175],[2130,2133,2136,2139,2142,2145,2148,2151],[2106,2109,2112,2115,2118,2121,2124,2127],[2082,2085,2088,2091,2094,2097,2100,2103],[2058,2061,2064,2067,2070,2073,2076,2079],[2034,2037,2040,2043,2046,2049,2052,2055],[2010,2013,2016,2019,2022,2025,2028,2031],[1986,1989,1992,1995,1998,2001,2004,2007],[1962,1965,1968,1971,1974,1977,1980,1983],[1938,1941,1944,1947,1950,1953,1956,1959],[1914,1917,1920,1923,1926,1929,1932,1935],[1890,1893,1896,1899,1902,1905,1908,1911],[1866,1869,1872,1875,1878,1881,1884,1887],[1842,1845,1848,1851,1854,1857,1860,1863],[1818,1821,1824,1827,1830,1833,1836,1839],[1794,1797,1800,1803,1806,1809,1812,1815],[1770,1773,1776,1779,1782,1785,1788,1791],[1746,1749,1752,1755,1758,1761,1764,1767],[1722,1725,1728,1731,1734,1737,1740,1743],[1698,1701,1704,1707,1710,1713,1716,1719],[1674,1677,1680,1683,1686,1689,1692,1695],[1650,1653,1656,1659,1662,1665,1668,1671],[1626,1629,1632,1635,1638,1641,1644,1647],[1602,1605,1608,1611,1614,1617,1620,1623],[1578,1581,1584,1587,1590,1593,1596,1599],[1554,1557,1560,1563,1566,1569,1572,1575],[1530,1533,1536,1539,1542,1545,1548,1551],[1506,1509,1512,1515,1518,1521,1524,1527],[1482,1485,1488,1491,1494,1497,1500,1503],[1458,1461,1464,1467,1470,1473,1476,1479],[1434,1437,1440,1443,1446,1449,1452,1455],[1410,1413,1416,1419,1422,1425,1428,1431],[1259,1268,1280,1303,1354,1375,1404,1407],[1181,1192,1198,1205,1213,1222,1231,1244],[235,352,473,591,711,830,947,1064]]
def blockId3587(left i:Nat):Nat:=((blockPlanIds3587[left-1]?).getD [])[i]?.getD 0
def targetId3587(left i:Nat):Nat:=
 ([235,352,473,591,711,830,947,1064][i]?.getD 0)+left
def skipId3587(block:Bool)(left i:Nat):Nat:=
 if block then blockId3587 left i else targetId3587 left i
def historicalSkipPlan3587(block:Bool)(left:Nat):SkipRowPlan3587:=
 {tagS:=skipId3587 block left 0,destS:=skipId3587 block left 1,
  actionS:=fun j=>skipId3587 block left (j+2),
  nextS:=if left>1 then skipId3587 block (left-1) 0 else if block then stateCheck3579 else selectedTag3579,
  move4:=if block && left==1 then 2 else 1}
def OSkipRows3587(raw:List Bool):Prop:=
 ∀block left a0,0<left→left≤(if block then 36 else 35)→a0≤3→
 SkipPlanRows3587 raw 2202 12 a0 (historicalSkipPlan3587 block left)
theorem skipPlanLink3587(block:Bool)(left j:Nat)(hj:j<left-1):
 (historicalSkipPlan3587 block (left-j)).nextS=(historicalSkipPlan3587 block (left-(j+1))).tagS:=by
 have h:1<left-j:=by omega
 have he:left-j-1=left-(j+1):=by omega
 simp [historicalSkipPlan3587,h,he]
theorem skipPlanMove3587(block:Bool)(left j:Nat)(hj:j<left-1):
 (historicalSkipPlan3587 block (left-j)).move4=1:=by
 have hn:left-j≠1:=by omega
 simp [historicalSkipPlan3587,hn]
-- Actual fixed interpreter skip group from physical first skiptag state.
-- Each internal row layout is supplied by the real expanded code bits;
-- the fixed group length is a STANDARD 1..36 control count.
include P in
theorem actualHistoricalSkip3587(raw:List Bool)(a0:Nat)(block:Bool)(left:Nat)
 (tu tv:Nat→Nat)(uu vv:Nat→Nat→Nat)(ds:Nat→A.α)
 (n T start ip W F p:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (skipId3587 block left 0)) ip W H0 V)
 (ha:a0≤3)(hleft:0<left)(hmax:left≤(if block then 36 else 35))
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=p)(hEnd:leP A (skipChainPos3587 A P start ds left) T)
 (hLayout:∀j,j<left→SkipRowLayout3587 A P V (skipChainPos3587 A P p ds j) (ds j) (tu j) (tv j) (uu j) (vv j))
 (hRows:OSkipRows3587 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (skipChainPos3587 A P start ds left)
  (num M (if block then stateCheck3579 else selectedTag3579)) ip W
  (atHead3555 A P (atHead3555 A P H0 3 (skipChainPos3587 A P p ds left)) 4
    (if block then A.succ (H0 (num M 4)) else H0 (num M 4))) V:=by
 let plans:=fun j=>historicalSkipPlan3587 block (left-j)
 have hre:left-1+1=left:=by omega
 have h0:(plans 0).tagS=skipId3587 block left 0:=by simp [plans,historicalSkipPlan3587]
 have hf0:Frame3378 A P (num M 2202) (num M 12) n T start (num M (plans 0).tagS) ip W H0 V:=by rw [h0];exact hBase
 have hTable:∀j,j≤left-1→SkipPlanRows3587 raw 2202 12 a0 (plans j):=by
   intro j hj
   exact hRows block (left-j) a0 (by omega) (by omega) ha
 have hLast:left-(left-1)=1:=by omega
 have hMove:moveI M (H0 (num M 4)) (if block then A.succ (H0 (num M 4)) else H0 (num M 4))
   (num M (plans (left-1)).move4):=by
   simp [plans,historicalSkipPlan3587,hLast]
   cases block
   · exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
   · exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P];rfl⟩)
 have hf:=actualSkipGroupFinish3587 A P raw 2202 12 a0 (left-1) plans tu tv uu vv ds n T start ip W F p
    (if block then A.succ (H0 (num M 4)) else H0 (num M 4)) H0 V hTrace hf0 hInput hIp hH
    (by rw [hre];exact hEnd) (fun j hj=>hLayout j (by omega)) hTable
    (fun j hj=>skipPlanLink3587 block left j hj) (fun j hj=>skipPlanMove3587 block left j hj) hMove
 rw [hre] at hf
 simpa [plans,historicalSkipPlan3587,hLast] using hf
#print axioms skipPlanLink3587
#print axioms skipPlanMove3587
#print axioms actualHistoricalSkip3587
end ATG.PAResearch.Z3587
