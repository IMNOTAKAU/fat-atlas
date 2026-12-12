import Std

/- Fat v1. The formal boundary begins at selected, scaled observations.
   All inequalities are exact. No probability model is asserted by the kernel. -/
namespace Fat

inductive Verdict where
  | supported
  | contradicted
  | inconclusive
  deriving DecidableEq, Repr

open Verdict

def hits (xs : List Nat) (cut : Nat) : Nat :=
  (xs.filter fun x => decide (cut ≤ x)).length

-- The score test at z = 2, with p expressed as an integer percentage.
def classify (k n p minimum : Nat) : Verdict :=
  if n < minimum then inconclusive
  else if 4*n*p*(100-p) < (100*k - n*p)^2 then supported
  else if 4*n*p*(100-p) < (n*p - 100*k)^2 then contradicted
  else inconclusive

def check (xs : List Nat) (cut p minimum : Nat) : Verdict :=
  classify (hits xs cut) xs.length p minimum

def both : Verdict → Verdict → Verdict
  | contradicted, _ | _, contradicted => contradicted
  | supported, supported => supported
  | _, _ => inconclusive

def every (xs : List Verdict) : Verdict := xs.foldr both supported

-- Reported numerical quantities enter as fractions with positive denominators.
def exceeds (a b : Int) : Verdict :=
  if a > b then supported else contradicted

def positiveInterval (lo hi : Int) : Verdict :=
  if lo > 0 then supported else if hi < 0 then contradicted else inconclusive

def survival (z : Int) (p denom : Nat) : Verdict :=
  if denom = 0 ∨ p * 20 ≥ denom ∨ z = 0 then inconclusive
  else if z > 0 then supported else contradicted

theorem survival_support (z : Int) (p denom : Nat)
    (h : survival z p denom = supported) : z > 0 ∧ p * 20 < denom := by
  unfold survival at h
  split at h
  · contradiction
  next h' =>
    split at h
    · omega
    · contradiction

theorem support_direction (k n p minimum : Nat)
    (h : classify k n p minimum = supported) :
    minimum ≤ n ∧ n*p < 100*k := by
  unfold classify at h
  split at h
  · contradiction
  next hn =>
    refine ⟨Nat.le_of_not_gt hn, ?_⟩
    by_cases le : 100*k ≤ n*p
    · simp [Nat.sub_eq_zero_of_le le] at h
      split at h <;> contradiction
    · exact Nat.lt_of_not_ge le

theorem every_supported (xs : List Verdict) :
    every xs = supported ↔ ∀ v ∈ xs, v = supported := by
  have pair (a b : Verdict) : both a b = supported ↔ a = supported ∧ b = supported := by
    cases a <;> cases b <;> simp [both]
  induction xs with
  | nil => simp [every]
  | cons a xs ih =>
    change both a (every xs) = supported ↔ _
    simp [pair, ih]

end Fat

-- Study SHA-256: 8aa363a128cb47d551067632c5beff3023f169b9d4ee2528cd522c43cea25557
-- Report SHA-256 (canonical JSON): 40d29060cdd2660aa09a7a860dbb83c0806c5a884c715224be8247d81ba0d4da
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- itp-aca-2009-m
def claim0 : Verdict := survival (6795250086732381) 10812479866019729 1000000000000000000000000000
theorem claim0_result : claim0 = supported := by
  decide +kernel
#print axioms claim0_result

-- itp-aca-2009-m-tjl
def claim1 : Verdict := survival (4446721382403287) 37457624424589277 100000000000000000000
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- itp-aca-2009-m-um
def claim2 : Verdict := survival (19445328723875517) 25915612660479363 500000000000000000
theorem claim2_result : claim2 = inconclusive := by
  decide +kernel
#print axioms claim2_result

-- itp-aca-2009-m-ut
def claim3 : Verdict := survival (802226986831653) 13824329269168537 100000000000000000000000000
theorem claim3_result : claim3 = supported := by
  decide +kernel
#print axioms claim3_result

-- itp-aca-2009-m-all-sites
def claim4 : Verdict := every [claim1, claim2, claim3]
theorem claim4_result : claim4 = inconclusive := by
  simp only [claim4, claim1_result, claim2_result, claim3_result]
  decide
#print axioms claim4_result

-- itp-aca-2009-m-omit-tjl
def claim5 : Verdict := survival (5832623119338053) 1364067905324241 250000000000000000000000
theorem claim5_result : claim5 = supported := by
  decide +kernel
#print axioms claim5_result

-- itp-aca-2009-m-omit-um
def claim6 : Verdict := survival (6943225879090921) 239528679539007 62500000000000000000000000
theorem claim6_result : claim6 = supported := by
  decide +kernel
#print axioms claim6_result

-- itp-aca-2009-m-omit-ut
def claim7 : Verdict := survival (39181171530113343) 8924333257667613 100000000000000000000
theorem claim7_result : claim7 = supported := by
  decide +kernel
#print axioms claim7_result

-- itp-aca-2009-m-robust
def claim8 : Verdict := every [claim0, claim5, claim6, claim7]
theorem claim8_result : claim8 = supported := by
  simp only [claim8, claim0_result, claim5_result, claim6_result, claim7_result]
  decide
#print axioms claim8_result

-- itp-aca-2013-m
def claim9 : Verdict := survival (145115226326699) 25806543548643 4000000000000000000000
theorem claim9_result : claim9 = supported := by
  decide +kernel
#print axioms claim9_result

-- itp-aca-2013-m-tjl
def claim10 : Verdict := survival (518035381148429) 1704392485116997 50000000000000000000
theorem claim10_result : claim10 = supported := by
  decide +kernel
#print axioms claim10_result

-- itp-aca-2013-m-um
def claim11 : Verdict := survival (27586043945274117) 2902438040845979 500000000000000000
theorem claim11_result : claim11 = supported := by
  decide +kernel
#print axioms claim11_result

-- itp-aca-2013-m-ut
def claim12 : Verdict := survival (1560453520482299) 9014746900184177 5000000000000000000
theorem claim12_result : claim12 = supported := by
  decide +kernel
#print axioms claim12_result

-- itp-aca-2013-m-all-sites
def claim13 : Verdict := every [claim10, claim11, claim12]
theorem claim13_result : claim13 = supported := by
  simp only [claim13, claim10_result, claim11_result, claim12_result]
  decide
#print axioms claim13_result

-- itp-aca-2013-m-omit-tjl
def claim14 : Verdict := survival (8328760080756279) 3121997184241479 100000000000000000000
theorem claim14_result : claim14 = supported := by
  decide +kernel
#print axioms claim14_result

-- itp-aca-2013-m-omit-um
def claim15 : Verdict := survival (5132668924303059) 28566214367102773 100000000000000000000000
theorem claim15_result : claim15 = supported := by
  decide +kernel
#print axioms claim15_result

-- itp-aca-2013-m-omit-ut
def claim16 : Verdict := survival (2455786038384747) 9034906351517659 10000000000000000000000
theorem claim16_result : claim16 = supported := by
  decide +kernel
#print axioms claim16_result

-- itp-aca-2013-m-robust
def claim17 : Verdict := every [claim9, claim14, claim15, claim16]
theorem claim17_result : claim17 = supported := by
  simp only [claim17, claim9_result, claim14_result, claim15_result, claim16_result]
  decide
#print axioms claim17_result

-- itp-m-both
def claim18 : Verdict := every [claim0, claim9]
theorem claim18_result : claim18 = supported := by
  simp only [claim18, claim0_result, claim9_result]
  decide
#print axioms claim18_result

-- itp-m-robust
def claim19 : Verdict := every [claim8, claim17]
theorem claim19_result : claim19 = supported := by
  simp only [claim19, claim8_result, claim17_result]
  decide
#print axioms claim19_result

-- itp-aca-2009-f
def claim20 : Verdict := survival (28195631307822557) 4808907050517359 1000000000000000000
theorem claim20_result : claim20 = supported := by
  decide +kernel
#print axioms claim20_result

-- itp-aca-2009-f-tjl
def claim21 : Verdict := survival (678925480001307) 2773547930248459 10000000000000000
theorem claim21_result : claim21 = inconclusive := by
  decide +kernel
#print axioms claim21_result

-- itp-aca-2009-f-um
def claim22 : Verdict := survival (7840005695532769) 1168808665082541 10000000000000000
theorem claim22_result : claim22 = inconclusive := by
  decide +kernel
#print axioms claim22_result

-- itp-aca-2009-f-ut
def claim23 : Verdict := survival (217722434481199) 29463832744592147 1000000000000000000
theorem claim23_result : claim23 = supported := by
  decide +kernel
#print axioms claim23_result

-- itp-aca-2009-f-all-sites
def claim24 : Verdict := every [claim21, claim22, claim23]
theorem claim24_result : claim24 = inconclusive := by
  simp only [claim24, claim21_result, claim22_result, claim23_result]
  decide
#print axioms claim24_result

-- itp-aca-2009-f-omit-tjl
def claim25 : Verdict := survival (1324229030974231) 8085988110546557 1000000000000000000
theorem claim25_result : claim25 = supported := by
  decide +kernel
#print axioms claim25_result

-- itp-aca-2009-f-omit-um
def claim26 : Verdict := survival (586983491302737) 2359733475976321 125000000000000000
theorem claim26_result : claim26 = supported := by
  decide +kernel
#print axioms claim26_result

-- itp-aca-2009-f-omit-ut
def claim27 : Verdict := survival (18931511327576807) 1166755477794967 20000000000000000
theorem claim27_result : claim27 = inconclusive := by
  decide +kernel
#print axioms claim27_result

-- itp-aca-2009-f-robust
def claim28 : Verdict := every [claim20, claim25, claim26, claim27]
theorem claim28_result : claim28 = inconclusive := by
  simp only [claim28, claim20_result, claim25_result, claim26_result, claim27_result]
  decide
#print axioms claim28_result

-- itp-aca-2013-f
def claim29 : Verdict := survival (29984336234948343) 6784281540659629 2500000000000000000
theorem claim29_result : claim29 = supported := by
  decide +kernel
#print axioms claim29_result

-- itp-aca-2013-f-tjl
def claim30 : Verdict := survival (9853404940277033) 1622284241680129 5000000000000000
theorem claim30_result : claim30 = inconclusive := by
  decide +kernel
#print axioms claim30_result

-- itp-aca-2013-f-um
def claim31 : Verdict := survival (9367686638529189) 30497111599826293 500000000000000000
theorem claim31_result : claim31 = inconclusive := by
  decide +kernel
#print axioms claim31_result

-- itp-aca-2013-f-ut
def claim32 : Verdict := survival (23281307012113057) 9952582261815751 500000000000000000
theorem claim32_result : claim32 = supported := by
  decide +kernel
#print axioms claim32_result

-- itp-aca-2013-f-all-sites
def claim33 : Verdict := every [claim30, claim31, claim32]
theorem claim33_result : claim33 = inconclusive := by
  simp only [claim33, claim30_result, claim31_result, claim32_result]
  decide
#print axioms claim33_result

-- itp-aca-2013-f-omit-tjl
def claim34 : Verdict := survival (1487473876485211) 5860769062799271 2000000000000000000
theorem claim34_result : claim34 = supported := by
  decide +kernel
#print axioms claim34_result

-- itp-aca-2013-f-omit-um
def claim35 : Verdict := survival (23495654236414123) 3759068149866819 200000000000000000
theorem claim35_result : claim35 = supported := by
  decide +kernel
#print axioms claim35_result

-- itp-aca-2013-f-omit-ut
def claim36 : Verdict := survival (20177432097598387) 2180900607545717 50000000000000000
theorem claim36_result : claim36 = supported := by
  decide +kernel
#print axioms claim36_result

-- itp-aca-2013-f-robust
def claim37 : Verdict := every [claim29, claim34, claim35, claim36]
theorem claim37_result : claim37 = supported := by
  simp only [claim37, claim29_result, claim34_result, claim35_result, claim36_result]
  decide
#print axioms claim37_result

-- itp-f-both
def claim38 : Verdict := every [claim20, claim29]
theorem claim38_result : claim38 = supported := by
  simp only [claim38, claim20_result, claim29_result]
  decide
#print axioms claim38_result

-- itp-f-robust
def claim39 : Verdict := every [claim28, claim37]
theorem claim39_result : claim39 = inconclusive := by
  simp only [claim39, claim28_result, claim37_result]
  decide
#print axioms claim39_result

-- itp-both-sexes
def claim40 : Verdict := every [claim18, claim38]
theorem claim40_result : claim40 = supported := by
  simp only [claim40, claim18_result, claim38_result]
  decide
#print axioms claim40_result
