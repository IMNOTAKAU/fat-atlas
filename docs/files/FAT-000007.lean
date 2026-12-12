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

-- Study SHA-256: 1dd66873a8985e42b13b2df129d186436dd718073a40dd9714d200bc7ae9aee7
-- Report SHA-256 (canonical JSON): 2042d2e79351fd0d39985652cca738728c798771cd265355410aa1e0056ffa9a
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- per-track-norm
def claim0 : Verdict := exceeds (554600) (526870)
theorem claim0_result : claim0 = supported := by
  decide +kernel
#print axioms claim0_result

-- shape-beats-base-mean
def claim1 : Verdict := exceeds (55779924524125537500000000000) (53996836786613525000000000000)
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- shape-beats-base-ci
def claim2 : Verdict := positiveInterval (866644755855787) (553192982994021)
theorem claim2_result : claim2 = supported := by
  decide +kernel
#print axioms claim2_result

-- shape-majority-wells
def claim3 : Verdict := exceeds (700) (450)
theorem claim3_result : claim3 = supported := by
  decide +kernel
#print axioms claim3_result

-- shape-test-well
def claim4 : Verdict := exceeds (14999587439643700000000000000) (14434598825596057031250000000)
theorem claim4_result : claim4 = supported := by
  decide +kernel
#print axioms claim4_result

-- primary-confirmed
def claim5 : Verdict := every [claim1, claim2, claim3, claim4]
theorem claim5_result : claim5 = supported := by
  simp only [claim5, claim1_result, claim2_result, claim3_result, claim4_result]
  decide
#print axioms claim5_result

-- raw-beats-shape-ci
def claim6 : Verdict := positiveInterval (22929334312022473) (3329706566739471)
theorem claim6_result : claim6 = supported := by
  decide +kernel
#print axioms claim6_result

-- shape-2h-beats-base-ci
def claim7 : Verdict := positiveInterval (1206276870599329) (1679476854648839)
theorem claim7_result : claim7 = supported := by
  decide +kernel
#print axioms claim7_result

-- median-1h
def claim8 : Verdict := positiveInterval (-1151547500858223) (13281026050630617)
theorem claim8_result : claim8 = inconclusive := by
  decide +kernel
#print axioms claim8_result

-- median-2h
def claim9 : Verdict := positiveInterval (-18979541931461577) (838553595110279)
theorem claim9_result : claim9 = inconclusive := by
  decide +kernel
#print axioms claim9_result
