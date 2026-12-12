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

-- Study SHA-256: 8e922095f35cbdcc2f978bd82186917bb37d1d161a61af4d481900afab499699
-- Report SHA-256 (canonical JSON): 2fafce13afb2f277a957926607f993c98ca9864d7a286409c656d033350b8a61
open Fat Fat.Verdict
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

-- bulk-rule
def claim0 : Verdict := exceeds (400) (600)
theorem claim0_result : claim0 = contradicted := by
  decide +kernel
#print axioms claim0_result

-- nuclear-envelope
def claim1 : Verdict := positiveInterval (8679250872652373) (14154161977712819)
theorem claim1_result : claim1 = supported := by
  decide +kernel
#print axioms claim1_result

-- plasma-membrane
def claim2 : Verdict := inconclusive -- unavailable estimate
theorem claim2_result : claim2 = inconclusive := by
  decide +kernel
#print axioms claim2_result

-- centrioles
def claim3 : Verdict := positiveInterval (-10319393006775207) (5343247620094093)
theorem claim3_result : claim3 = inconclusive := by
  decide +kernel
#print axioms claim3_result

-- nucleus
def claim4 : Verdict := positiveInterval (1495831022153639) (1321124856340789)
theorem claim4_result : claim4 = supported := by
  decide +kernel
#print axioms claim4_result

-- assigned-map
def claim5 : Verdict := every [claim0, claim1, claim2, claim3, claim4]
theorem claim5_result : claim5 = contradicted := by
  simp only [claim5, claim0_result, claim1_result, claim2_result, claim3_result, claim4_result]
  decide
#print axioms claim5_result

-- microtubules
def claim6 : Verdict := positiveInterval (47963978544597) (763979365107233)
theorem claim6_result : claim6 = supported := by
  decide +kernel
#print axioms claim6_result

-- golgi
def claim7 : Verdict := positiveInterval (-29793553511155797) (283591144142303)
theorem claim7_result : claim7 = inconclusive := by
  decide +kernel
#print axioms claim7_result

-- lysosomes
def claim8 : Verdict := positiveInterval (-882286644994381) (125996301659669)
theorem claim8_result : claim8 = inconclusive := by
  decide +kernel
#print axioms claim8_result

-- mitochondria
def claim9 : Verdict := positiveInterval (3304429927659411) (4595318027771713)
theorem claim9_result : claim9 = supported := by
  decide +kernel
#print axioms claim9_result

-- endosomes
def claim10 : Verdict := positiveInterval (-7024138586394563) (460409790593329)
theorem claim10_result : claim10 = inconclusive := by
  decide +kernel
#print axioms claim10_result

-- peroxisomes
def claim11 : Verdict := positiveInterval (-2791991995546373) (3114187490079307)
theorem claim11_result : claim11 = inconclusive := by
  decide +kernel
#print axioms claim11_result

-- er-sec61b
def claim12 : Verdict := positiveInterval (-1168097013814361) (-1536786055053349)
theorem claim12_result : claim12 = contradicted := by
  decide +kernel
#print axioms claim12_result

-- er-serca2
def claim13 : Verdict := positiveInterval (-4636331605647159) (3753171617050543)
theorem claim13_result : claim13 = inconclusive := by
  decide +kernel
#print axioms claim13_result

-- histones
def claim14 : Verdict := positiveInterval (-2108592186827147) (25808924392875113)
theorem claim14_result : claim14 = inconclusive := by
  decide +kernel
#print axioms claim14_result

-- speckles
def claim15 : Verdict := positiveInterval (-1782883356829801) (-2400007075192309)
theorem claim15_result : claim15 = contradicted := by
  decide +kernel
#print axioms claim15_result

-- nucleoli-gc
def claim16 : Verdict := positiveInterval (18731611172629397) (2259451042870839)
theorem claim16_result : claim16 = supported := by
  decide +kernel
#print axioms claim16_result

-- nucleoli-dfc
def claim17 : Verdict := positiveInterval (8370825117613289) (4298443661777893)
theorem claim17_result : claim17 = supported := by
  decide +kernel
#print axioms claim17_result
