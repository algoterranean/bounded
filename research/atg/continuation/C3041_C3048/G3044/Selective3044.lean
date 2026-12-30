import Std
namespace Selective3044
theorem fair_abort_count {N s:Nat}(h:s≤N):2*s+(N-s)=N+s := by omega
theorem positive_advantage {N s:Nat}(h:s≤N)(hs:0<s):N<2*s+(N-s) := by omega
theorem success_sound {b p:Bool}(a:Prop)(h:a→p=b)(ha:a):p=b := h ha
theorem failure_random_exact (b:Bool):((if false=b then 1 else 0):Nat)+(if true=b then 1 else 0)=1 := by cases b <;> decide

theorem target_embedding_count {N t s:Nat}(h:s≤N*t):
    2*s+(N*t-s)=N*t+s := fair_abort_count h

#print axioms target_embedding_count
#print axioms fair_abort_count
#print axioms positive_advantage
#print axioms success_sound
#print axioms failure_random_exact
end Selective3044
