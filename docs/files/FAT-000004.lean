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

-- Study SHA-256: c75674081dac510b19eb97ce2808d0b6e243a0d4207be00acf716bfa4f114744
-- Report SHA-256 (canonical JSON): 1c84493a884d32510793874251d9c0697068671ca454ba26a601ec495bd93b63
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- direction
def claim0 : Verdict := exceeds (15800) (12550)
theorem claim0_result : claim0 = supported := by
  decide +kernel
#print axioms claim0_result

-- family-range
def claim1 : Verdict := exceeds (1140682) (1000000)
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- simultaneous
def claim2 : Verdict := exceeds (12200) (9350)
theorem claim2_result : claim2 = supported := by
  decide +kernel
#print axioms claim2_result

-- near
def claim3 : Verdict := exceeds (4700) (4950)
theorem claim3_result : claim3 = contradicted := by
  decide +kernel
#print axioms claim3_result

-- middle
def claim4 : Verdict := exceeds (5000) (3800)
theorem claim4_result : claim4 = supported := by
  decide +kernel
#print axioms claim4_result

-- wide
def claim5 : Verdict := exceeds (6100) (3800)
theorem claim5_result : claim5 = supported := by
  decide +kernel
#print axioms claim5_result

-- order-small
def claim6 : Verdict := exceeds (7300) (5700)
theorem claim6_result : claim6 = supported := by
  decide +kernel
#print axioms claim6_result

-- order-medium
def claim7 : Verdict := exceeds (8500) (6850)
theorem claim7_result : claim7 = supported := by
  decide +kernel
#print axioms claim7_result

-- order-both
def claim8 : Verdict := every [claim6, claim7]
theorem claim8_result : claim8 = supported := by
  simp only [claim8, claim6_result, claim7_result]
  decide
#print axioms claim8_result

-- size-small
def claim9 : Verdict := exceeds (10598517000000) (9099948875000)
theorem claim9_result : claim9 = supported := by
  decide +kernel
#print axioms claim9_result

-- size-medium
def claim10 : Verdict := exceeds (9413043500000) (8506484600000)
theorem claim10_result : claim10 = supported := by
  decide +kernel
#print axioms claim10_result

-- size-both
def claim11 : Verdict := every [claim9, claim10]
theorem claim11_result : claim11 = supported := by
  simp only [claim11, claim9_result, claim10_result]
  decide
#print axioms claim11_result

-- individual-small
def claim12 : Verdict := exceeds (2911983640000) (2965597000000)
theorem claim12_result : claim12 = contradicted := by
  decide +kernel
#print axioms claim12_result

-- individual-medium
def claim13 : Verdict := exceeds (42532423000000) (41924276500000)
theorem claim13_result : claim13 = supported := by
  decide +kernel
#print axioms claim13_result

-- individual-both
def claim14 : Verdict := every [claim12, claim13]
theorem claim14_result : claim14 = contradicted := by
  simp only [claim14, claim12_result, claim13_result]
  decide
#print axioms claim14_result

-- memory-small
def claim15 : Verdict := exceeds (51397037500) (49350562500)
theorem claim15_result : claim15 = supported := by
  decide +kernel
#print axioms claim15_result

-- memory-medium
def claim16 : Verdict := exceeds (3230277560000) (3042183000000)
theorem claim16_result : claim16 = supported := by
  decide +kernel
#print axioms claim16_result

-- memory-both
def claim17 : Verdict := every [claim15, claim16]
theorem claim17_result : claim17 = supported := by
  simp only [claim17, claim15_result, claim16_result]
  decide
#print axioms claim17_result

-- confidence-small
def claim18 : Verdict := positiveInterval (-1712167) (10330569)
theorem claim18_result : claim18 = inconclusive := by
  decide +kernel
#print axioms claim18_result

-- confidence-medium
def claim19 : Verdict := positiveInterval (-3158989) (797137)
theorem claim19_result : claim19 = inconclusive := by
  decide +kernel
#print axioms claim19_result

-- confidence-both
def claim20 : Verdict := every [claim18, claim19]
theorem claim20_result : claim20 = inconclusive := by
  simp only [claim20, claim18_result, claim19_result]
  decide
#print axioms claim20_result

-- place-small
def claim21 : Verdict := exceeds (98701125000) (113954487500)
theorem claim21_result : claim21 = contradicted := by
  decide +kernel
#print axioms claim21_result

-- place-medium
def claim22 : Verdict := exceeds (608436600000) (713142520000)
theorem claim22_result : claim22 = contradicted := by
  decide +kernel
#print axioms claim22_result

-- place-both
def claim23 : Verdict := every [claim21, claim22]
theorem claim23_result : claim23 = contradicted := by
  simp only [claim23, claim21_result, claim22_result]
  decide
#print axioms claim23_result

-- combined-small
def claim24 : Verdict := exceeds (1027940750000) (1211498312500)
theorem claim24_result : claim24 = contradicted := by
  decide +kernel
#print axioms claim24_result

-- combined-medium
def claim25 : Verdict := exceeds (40378469500000) (42769541000000)
theorem claim25_result : claim25 = contradicted := by
  decide +kernel
#print axioms claim25_result

-- combined-both
def claim26 : Verdict := every [claim24, claim25]
theorem claim26_result : claim26 = contradicted := by
  simp only [claim26, claim24_result, claim25_result]
  decide
#print axioms claim26_result

-- grandmother-small
def claim27 : Verdict := inconclusive -- unavailable estimate
theorem claim27_result : claim27 = inconclusive := by
  decide +kernel
#print axioms claim27_result

-- grandmother-medium
def claim28 : Verdict := inconclusive -- unavailable estimate
theorem claim28_result : claim28 = inconclusive := by
  decide +kernel
#print axioms claim28_result

-- grandmother-both
def claim29 : Verdict := every [claim27, claim28]
theorem claim29_result : claim29 = inconclusive := by
  simp only [claim29, claim27_result, claim28_result]
  decide
#print axioms claim29_result
