import FirstExit3538
namespace ATG.PAResearch.L3538
set_option maxRecDepth 15000
set_option maxHeartbeats 6000000

-- Fixed historical integrated table (2202 live states). Test
-- family starts after seal14 at state16; exits carry22 or YES2202.
def oldTestStates3538:List Nat:=[16,18,20,23,24,25,29,30,31,32,33,36,38,39,43,44,45,46,52,53,56,57,58,59,62,63,64,65,66,67,68,69,72,73,76,77,78,79,82,83,84,85,86,87,88,89,92,93,95,96,97,98,100,101,102,104,105,106,107,108,109,111,112,113,114,115,116,117,118,119,120,121,122,124,125,126,127,128,129,130,131,133,134,135,136,137,138,139,140,141,142,143,144,145,146,147,148,150,151,152,153,154,155,156,157,158,159,160,161,162,163,164,165,166,167,168,169,170,171,172,173,174,175,176,177,178,179,180,181,183,184,185,186,187,188,190,191,192,193,194,195,196,197,198,199,200,201,204,205,206,207,208,209,210,211,212,213,214,215,216,217,218,219,220,221,222,223,224,225,226,227,231,232]

theorem oldTestCount3538:oldTestStates3538.length=173:=by decide
theorem oldTestLive3538:∀s∈oldTestStates3538,s<2202:=by decide
theorem oldTestEntry3538:16∈oldTestStates3538:=by decide
theorem oldTestNoExit3538:22∉oldTestStates3538∧2202∉oldTestStates3538:=by decide
#print axioms oldTestCount3538
#print axioms oldTestLive3538
#print axioms oldTestEntry3538
#print axioms oldTestNoExit3538
end ATG.PAResearch.L3538
