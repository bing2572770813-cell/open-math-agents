import OMAStatements.S_oeis_a194091
import Mathlib

open scoped BigOperators

namespace MathToolbox

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Substitution by `X * g` only uses coefficients up to the requested degree. -/
theorem coeff_subst_X_mul (f g : PowerSeries R) (n : ℕ) :
    coeff n (f.subst (X * g)) =
      ∑ k ∈ Finset.range (n + 1), coeff k f * coeff (n - k) (g ^ k) := by
  classical
  have hs : HasSubst (X * g) := .of_constantCoeff_zero' (by simp)
  rw [coeff_subst' hs]
  calc
    _ = ∑ k ∈ Finset.range (n + 1), coeff k f • coeff n ((X * g) ^ k) := by
      apply finsum_eq_sum_of_support_subset
      intro k hk
      by_contra hn
      have hk' : ¬ k ≤ n := fun h => hn (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
      exact hk (by simp [mul_pow, coeff_X_pow_mul', hk'])
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      rw [mul_pow, coeff_X_pow_mul', if_pos hk', smul_eq_mul]

/-- When `g` has constant coefficient one, substitution by `X * g`
preserves and reflects equality of all coefficients through any degree. -/
theorem coeff_prefix_subst_X_mul_iff (f h g : PowerSeries R)
    (hg : constantCoeff g = 1) (N : ℕ) :
    (∀ n ≤ N, coeff n (f.subst (X * g)) = coeff n (h.subst (X * g))) ↔
      (∀ n ≤ N, coeff n f = coeff n h) := by
  constructor
  · intro he n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hs := he n hn
      rw [coeff_subst_X_mul, coeff_subst_X_mul, Finset.sum_range_succ,
        Finset.sum_range_succ] at hs
      have hp : (∑ k ∈ Finset.range n, coeff k f * coeff (n - k) (g ^ k)) =
          ∑ k ∈ Finset.range n, coeff k h * coeff (n - k) (g ^ k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        rw [ih k hkn (hkn.le.trans hn)]
      simpa [hp, coeff_zero_eq_constantCoeff_apply, hg] using hs
  · intro he n hn
    rw [coeff_subst_X_mul, coeff_subst_X_mul]
    apply Finset.sum_congr rfl
    intro k hk
    rw [he k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans hn)]

/-- The degree `n` coefficient equation for `f(X * g) = h` determines
`coeff n f` from the lower coefficients of `f`. -/
theorem coeff_eq_sub_of_subst_X_mul (f g h : PowerSeries R)
    (hg : constantCoeff g = 1) (n : ℕ)
    (he : f.subst (X * g) = h) :
    coeff n f =
      coeff n h - (∑ k ∈ Finset.range n, coeff k f * coeff (n - k) (g ^ k)) := by
  have hc : coeff n (f.subst (X * g)) = coeff n h := congrArg (coeff n) he
  rw [coeff_subst_X_mul, Finset.sum_range_succ] at hc
  apply eq_sub_iff_add_eq.mpr
  simpa [add_comm, coeff_zero_eq_constantCoeff_apply, hg] using hc

/-- A coefficient of a power can be computed by summing over bounded
degree assignments, with no dependence on the finitely supported representation. -/
theorem coeff_pow_bounded (f : PowerSeries R) (k d N : ℕ) (hle : d ≤ N) :
    coeff d (f ^ k) = ∑ s : Fin k → Fin (N + 1),
      if (∑ i, (s i).val) = d then ∏ i, coeff (s i).val f else 0 := by
  classical
  have hprod : (∏ _ : Fin k, f) = f ^ k := by simp
  rw [← hprod, PowerSeries.coeff_prod (fun _ : Fin k => f) d Finset.univ]
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun l hl i => ⟨l i, by
    have hsum := (Finset.mem_finsuppAntidiag.mp hl).1
    have hi : l i ≤ ∑ j, l j :=
      Finset.single_le_sum (f := fun j => l j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact Nat.lt_succ_of_le (hi.trans (hsum.le.trans hle))⟩)
  · intro l hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_finsuppAntidiag.mp hl).1⟩
  · intro l _ l' _ h
    ext i
    exact congrArg (fun s : Fin k → Fin (N + 1) => (s i).val) h
  · intro s hs
    let l : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun i => (s i).val)
    have hl : l ∈ Finset.finsuppAntidiag Finset.univ d :=
      Finset.mem_finsuppAntidiag.mpr ⟨(Finset.mem_filter.mp hs).2, Finset.subset_univ _⟩
    exact ⟨l, hl, funext fun i => Fin.ext rfl⟩
  · intro l hl
    rfl


end MathToolbox


namespace MathToolbox.Octant

/-- One lattice step in the four coordinate directions. -/
def step (f : ℤ → ℤ → ℤ) (x y : ℤ) : ℤ :=
  f (x + 1) y + f (x - 1) y + f x (y + 1) + f x (y - 1)

abbrev inside (x y : ℤ) : Prop := 0 < y ∧ y < x

/-- Reflection cancellation at the two walls of the strict octant. -/
def Alternating (f : ℤ → ℤ → ℤ) : Prop :=
  (∀ x y, f y x = - f x y) ∧ (∀ x y, f x (-y) = - f x y)

theorem alternating_step {f : ℤ → ℤ → ℤ} (h : Alternating f) :
    Alternating (step f) := by
  constructor
  · intro x y
    unfold step
    rw [h.1 x (y + 1), h.1 x (y - 1), h.1 (x + 1) y, h.1 (x - 1) y]
    ring
  · intro x y
    unfold step
    rw [show -y + 1 = -(y - 1) by ring, show -y - 1 = -(y + 1) by ring,
      h.2, h.2, h.2, h.2]
    ring

theorem wall_zero {f : ℤ → ℤ → ℤ} (h : Alternating f) (x : ℤ) :
    f x x = 0 ∧ f x 0 = 0 := by
  have h₁ := h.1 x x
  have h₂ := h.2 x 0
  simp only [neg_zero] at h₂
  omega

/-- Endpoints after (n) steps, discarding a walk when it leaves the octant. -/
def killed (seed : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0, x, y => if inside x y then seed x y else 0
  | n + 1, x, y => if inside x y then step (killed seed n) x y else 0

def free (seed : ℤ → ℤ → ℤ) : ℕ → ℤ → ℤ → ℤ
  | 0 => seed
  | n + 1 => step (free seed n)

/-- A signed extension of the initial data computes the killed recurrence
inside the chamber. Only the cancellation on the two walls is used. -/
theorem killed_eq_free_of_alternating {seed signed : ℤ → ℤ → ℤ} (ha : Alternating signed)
    (hseed : ∀ x y, inside x y → seed x y = signed x y) (n : ℕ) :
    ∀ x y, inside x y → killed seed n x y = free signed n x y := by
  have halt (j : ℕ) : Alternating (free signed j) := by
    induction j with
    | zero => exact ha
    | succ _ ih => exact alternating_step ih
  induction n with
  | zero =>
    intro x y h
    simpa only [killed, free, if_pos h] using hseed x y h
  | succ n ih =>
    intro x y h
    have hy := h.1
    have hxy := h.2
    have p₁ : inside (x + 1) y := ⟨hy, by omega⟩
    have compare (u v : ℤ) (hv : 0 ≤ v) (hu : v ≤ u) :
        killed seed n u v = free signed n u v := by
      by_cases hi : inside u v
      · exact ih u v hi
      · have hz : killed seed n u v = 0 := by cases n <;> simp [killed, hi]
        rw [hz]
        have hw : v = 0 ∨ v = u := by unfold inside at hi; omega
        rcases hw with he | he
        · rw [he, (wall_zero (halt n) u).2]
        · rw [he, (wall_zero (halt n) u).1]
    rw [killed, if_pos h, free, step, step, ih _ _ p₁,
      compare (x - 1) y (by omega) (by omega),
      compare x (y + 1) (by omega) (by omega),
      compare x (y - 1) (by omega) (by omega)]

def delta (a b x y : ℤ) : ℤ := if x = a ∧ y = b then 1 else 0

def oddDelta (a x : ℤ) : ℤ := (if x = a then 1 else 0) - (if x = -a then 1 else 0)

/-- Signed orbit of an interior starting point under sign flips and swaps. -/
def signedDelta (a b x y : ℤ) : ℤ :=
  oddDelta a x * oddDelta b y - oddDelta b x * oddDelta a y

theorem oddDelta_neg (a x : ℤ) : oddDelta a (-x) = -oddDelta a x := by
  unfold oddDelta
  simp only [neg_eq_iff_eq_neg, neg_neg]
  ring

theorem signedDelta_alternating (a b : ℤ) : Alternating (signedDelta a b) := by
  constructor <;> intro x y <;> unfold signedDelta
  · ring
  · rw [oddDelta_neg, oddDelta_neg]
    ring

theorem signedDelta_eq_delta {a b x y : ℤ} (hab : inside a b) (hxy : inside x y) :
    signedDelta a b x y = delta a b x y := by
  have h₁ : x ≠ -a := by omega
  have h₂ : x ≠ -b := by omega
  have h₃ : y ≠ -a := by omega
  have h₄ : y ≠ -b := by omega
  have hab' : a ≠ b := by omega
  have hba' : b ≠ a := hab'.symm
  simp only [signedDelta, oddDelta, delta, if_neg h₁, if_neg h₂, if_neg h₃, if_neg h₄, sub_zero]
  by_cases hxa : x = a <;> by_cases hyb : y = b <;> by_cases hxb : x = b <;>
    by_cases hya : y = a <;> simp only [*, if_true, if_false,
      and_false, and_true, mul_zero, mul_one, sub_self] <;> omega

/-- Reflection formula for any starting and ending points inside the chamber. -/
theorem killed_delta_eq_signed_free {a b x y : ℤ} (hab : inside a b) (hxy : inside x y)
    (n : ℕ) : killed (delta a b) n x y = free (signedDelta a b) n x y :=
  killed_eq_free_of_alternating (signedDelta_alternating a b)
    (fun _ _ h => (signedDelta_eq_delta hab h).symm) n x y hxy

/-- Binomial coefficients with integer index, extended by zero on the left. -/
def binomial (n : ℕ) (j : ℤ) : ℤ :=
  if 0 ≤ j then (n.choose j.toNat : ℤ) else 0

theorem binomial_pascal (n : ℕ) (j : ℤ) :
    binomial (n + 1) j = binomial n (j - 1) + binomial n j := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => norm_num [binomial]
    | succ k =>
      rw [show Int.ofNat (k + 1) - 1 = Int.ofNat k by change (↑(k + 1) : ℤ) - 1 = ↑k; push_cast; ring]
      have hk : 0 ≤ (k : ℤ) + 1 := by omega
      simp [binomial, Nat.choose_succ_succ', hk]
  | negSucc k =>
    have h₁ : ¬ 0 ≤ Int.negSucc k := by omega
    simp [binomial, h₁]

theorem binomial_zero (j : ℤ) : binomial 0 j = if j = 0 then 1 else 0 := by
  cases j with
  | ofNat k =>
    cases k with
    | zero => simp [binomial]
    | succ k =>
      simp [binomial]
      omega
  | negSucc k => simp [binomial]

/-- The free kernel in rotated coordinates. The two coordinates index the
numbers of positive steps in independent signed walks. -/
theorem free_delta_rotated (a b : ℤ) (n : ℕ) (u v : ℤ) :
    free (delta a b) n (a + u + v - n) (b + u - v) =
      binomial n u * binomial n v := by
  induction n generalizing u v with
  | zero =>
    simp only [free, Nat.cast_zero, sub_zero, delta, binomial_zero]
    by_cases h : u = 0 ∧ v = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · have h' : ¬ (a + u + v = a ∧ b + u - v = b) := by omega
      rw [if_neg h']
      by_cases hu : u = 0
      · have hv : v ≠ 0 := fun hv => h ⟨hu, hv⟩
        simp [hu, hv]
      · simp [hu]
  | succ n ih =>
    let x := a + u + v - (↑(n + 1) : ℤ)
    let y := b + u - v
    change step (free (delta a b) n) x y = _
    have hx₁ : free (delta a b) n (x + 1) y = binomial n u * binomial n v := by
      rw [show x + 1 = a + u + v - n by dsimp [x]; omega]
      exact ih u v
    have hx₂ : free (delta a b) n (x - 1) y =
        binomial n (u - 1) * binomial n (v - 1) := by
      rw [show x - 1 = a + (u - 1) + (v - 1) - n by dsimp [x]; omega,
        show y = b + (u - 1) - (v - 1) by dsimp [y]; omega]
      exact ih (u - 1) (v - 1)
    have hy₁ : free (delta a b) n x (y + 1) = binomial n u * binomial n (v - 1) := by
      rw [show x = a + u + (v - 1) - n by dsimp [x]; omega,
        show y + 1 = b + u - (v - 1) by dsimp [y]; omega]
      exact ih u (v - 1)
    have hy₂ : free (delta a b) n x (y - 1) = binomial n (u - 1) * binomial n v := by
      rw [show x = a + (u - 1) + v - n by dsimp [x]; omega,
        show y - 1 = b + (u - 1) - v by dsimp [y]; omega]
      exact ih (u - 1) v
    rw [step, hx₁, hx₂, hy₁, hy₂, binomial_pascal, binomial_pascal]
    ring

/-- Endpoints of the wrong parity are unreachable in the free recurrence. -/
theorem free_delta_of_odd (a b : ℤ) (n : ℕ) (x y : ℤ)
    (h : (x - a + (y - b) + n) % 2 ≠ 0) :
    free (delta a b) n x y = 0 := by
  induction n generalizing x y with
  | zero =>
    rw [free, delta, if_neg]
    rintro ⟨rfl, rfl⟩
    simp at h
  | succ n ih =>
    rw [free, step, ih (x + 1) y (by omega), ih (x - 1) y (by omega),
      ih x (y + 1) (by omega), ih x (y - 1) (by omega)]
    rfl

/-- The free recurrence at arbitrary endpoints: two ordinary binomial factors
after rotation, with a parity gate before division by two. -/
theorem free_delta_closed (a b : ℤ) (n : ℕ) (x y : ℤ) :
    free (delta a b) n x y =
      if (x - a + (y - b) + n) % 2 = 0 then
        binomial n ((x - a + (y - b) + n) / 2) *
          binomial n ((x - a - (y - b) + n) / 2)
      else 0 := by
  split_ifs with h
  · simpa only [show a + (x - a + (y - b) + n) / 2 +
          (x - a - (y - b) + n) / 2 - n = x by omega,
        show b + (x - a + (y - b) + n) / 2 -
          (x - a - (y - b) + n) / 2 = y by omega]
      using free_delta_rotated a b n ((x - a + (y - b) + n) / 2)
        ((x - a - (y - b) + n) / 2)
  · exact free_delta_of_odd a b n x y h

theorem free_sub (f g : ℤ → ℤ → ℤ) (n : ℕ) (x y : ℤ) :
    free (fun u v => f u v - g u v) n x y = free f n x y - free g n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [free, step, ih]; ring

theorem free_add (f g : ℤ → ℤ → ℤ) (n : ℕ) (x y : ℤ) :
    free (fun u v => f u v + g u v) n x y = free f n x y + free g n x y := by
  induction n generalizing x y with
  | zero => rfl
  | succ n ih => simp only [free, step, ih]; ring

private theorem signedDelta_expand (a b : ℤ) :
    signedDelta a b = fun x y =>
      ((delta a b x y - delta a (-b) x y) - (delta (-a) b x y - delta (-a) (-b) x y)) -
      ((delta b a x y - delta b (-a) x y) - (delta (-b) a x y - delta (-b) (-a) x y)) := by
  funext x y
  have h (c d : ℤ) :
      delta c d x y = (if x = c then 1 else 0) * (if y = d then 1 else 0) := by
    by_cases hc : x = c <;> simp [delta, hc]
  simp only [signedDelta, oddDelta, h]
  ring

/-- Eight reflected kernels evaluated at the return point (2,1). -/
theorem octant_return_binomial (n : ℕ) :
    killed (delta 2 1) (2 * n) 2 1 =
      binomial (2*n) n * binomial (2*n) n
      - binomial (2*n) (n+1) * binomial (2*n) (n-1)
      - binomial (2*n) (n+2) * binomial (2*n) (n+2)
      + binomial (2*n) (n+3) * binomial (2*n) (n+1)
      - binomial (2*n) n * binomial (2*n) (n+1)
      + binomial (2*n) (n+2) * binomial (2*n) (n-1)
      + binomial (2*n) (n+1) * binomial (2*n) (n+2)
      - binomial (2*n) (n+3) * binomial (2*n) n := by
  rw [killed_delta_eq_signed_free (by decide) (by decide), signedDelta_expand]
  simp only [free_sub]
  have K (a b u v : ℤ) (hx : a + u + v - (↑(2 * n) : ℤ) = 2)
      (hy : b + u - v = 1) :
      free (delta a b) (2 * n) 2 1 = binomial (2*n) u * binomial (2*n) v := by
    simpa only [hx, hy] using free_delta_rotated a b (2 * n) u v
  rw [K 2 1 n n (by omega) (by omega),
    K 2 (-1) (n+1) (n-1) (by omega) (by omega),
    K (-2) 1 (n+2) (n+2) (by omega) (by omega),
    K (-2) (-1) (n+3) (n+1) (by omega) (by omega),
    K 1 2 n (n+1) (by omega) (by omega),
    K 1 (-2) (n+2) (n-1) (by omega) (by omega),
    K (-1) 2 (n+1) (n+2) (by omega) (by omega),
    K (-1) (-2) (n+3) n (by omega) (by omega)]
  ring

/-- Reflection of the zero-extended binomial row holds for every integer index. -/
theorem binomial_reflect (m : ℕ) (j : ℤ) :
    binomial m ((m : ℤ) - j) = binomial m j := by
  have outside (k : ℤ) (hk : (m : ℤ) < k) : binomial m k = 0 := by
    have h₀ : 0 ≤ k := by omega
    rw [binomial, if_pos h₀, Nat.choose_eq_zero_of_lt (show m < k.toNat by omega)]
    rfl
  by_cases hj : 0 ≤ j
  · by_cases h : j ≤ (m : ℤ)
    · have h₀ : 0 ≤ (m : ℤ) - j := by omega
      rw [binomial, binomial, if_pos h₀, if_pos hj,
        show ((m : ℤ) - j).toNat = m - j.toNat by omega,
        Nat.choose_symm (show j.toNat ≤ m by omega)]
    · rw [outside j (by omega), binomial, if_neg (by omega)]
  · rw [outside ((m : ℤ) - j) (by omega), binomial, if_neg hj]

theorem binomial_two_steps (m : ℕ) (j : ℤ) :
    binomial (m + 2) (j + 1) =
      binomial m (j - 1) + 2 * binomial m j + binomial m (j + 1) := by
  rw [show m + 2 = (m + 1) + 1 by omega, binomial_pascal,
    add_sub_cancel_right, binomial_pascal, binomial_pascal, add_sub_cancel_right]
  ring

private theorem catalan_binomial_sub (n : ℕ) :
    (catalan n : ℤ) = binomial (2 * n) n - binomial (2 * n) (n + 1) := by
  have hc : ((n : ℤ) + 1) * (catalan n : ℤ) = ((2 * n).choose n : ℤ) := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom n
  have hb : (((2 * n).choose (n + 1) : ℤ)) * (n + 1) =
      ((2 * n).choose n : ℤ) * n := by
    have h := Nat.choose_succ_right_eq (2 * n) n
    rw [show 2 * n - n = n by omega] at h
    exact_mod_cast h
  have hn : (0 : ℤ) ≤ n := by omega
  have hn' : (0 : ℤ) ≤ (n : ℤ) + 1 := by omega
  rw [binomial, binomial, if_pos hn, if_pos hn']
  simp only [Int.toNat_natCast, show ((n : ℤ) + 1).toNat = n + 1 by omega]
  apply mul_left_cancel₀ (show (n : ℤ) + 1 ≠ 0 by omega)
  nlinarith only [hc, hb]

private theorem binomial_even_reflect (n : ℕ) :
    binomial (2 * n) ((n : ℤ) - 1) = binomial (2 * n) (n + 1) := by
  simpa only [show (↑(2 * n) : ℤ) - ((n : ℤ) + 1) = n - 1 by omega]
    using binomial_reflect (2 * n) ((n : ℤ) + 1)

private theorem catalan_succ_binomial_sub (n : ℕ) :
    (catalan (n + 1) : ℤ) = binomial (2 * n) n - binomial (2 * n) (n + 2) := by
  rw [catalan_binomial_sub]
  simp only [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.cast_add, Nat.cast_one]
  rw [binomial_two_steps, binomial_two_steps, binomial_even_reflect, add_sub_cancel_right]
  ring

private theorem catalan_two_steps_binomial (n : ℕ) :
    (catalan (n + 2) : ℤ) = 2 * binomial (2 * n) n + binomial (2 * n) (n + 1) -
      2 * binomial (2 * n) (n + 2) - binomial (2 * n) (n + 3) := by
  rw [show n + 2 = (n + 1) + 1 by omega, catalan_succ_binomial_sub]
  simp only [show 2 * (n + 1) = 2 * n + 2 by omega, Nat.cast_add, Nat.cast_one]
  rw [show (n : ℤ) + 1 + 2 = (n + 2 : ℤ) + 1 by ring,
    binomial_two_steps, binomial_two_steps, binomial_even_reflect,
    show (n : ℤ) + 2 - 1 = n + 1 by ring,
    show (n : ℤ) + 2 + 1 = n + 3 by ring]
  ring

/-- The strict octant return count is the two-by-two Catalan determinant. -/
theorem octant_return_catalan (n : ℕ) :
    killed (delta 2 1) (2 * n) 2 1 =
      (catalan n : ℤ) * catalan (n + 2) - (catalan (n + 1) : ℤ)^2 := by
  rw [octant_return_binomial, binomial_even_reflect, catalan_two_steps_binomial,
    catalan_succ_binomial_sub, catalan_binomial_sub]
  ring

/-- Walks from `(a,b)` to `(x,y)` with every vertex in the strict octant.
The four summands record the predecessor of the last vertex; the first
summand comes from `(x+1,y)`, the second from `(x-1,y)`, and so on. -/
def Walk (a b : ℤ) : ℕ → ℤ → ℤ → Type
  | 0, x, y => if inside x y ∧ x = a ∧ y = b then Unit else Empty
  | n + 1, x, y => if inside x y then
      ((Walk a b n (x + 1) y ⊕ Walk a b n (x - 1) y) ⊕
        Walk a b n x (y + 1)) ⊕ Walk a b n x (y - 1)
      else Empty

instance walkFinite (a b : ℤ) (n : ℕ) (x y : ℤ) : Finite (Walk a b n x y) := by
  induction n generalizing x y with
  | zero =>
    rw [Walk]
    split <;> infer_instance
  | succ n ih =>
    rw [Walk]
    split
    · let h₁ := ih (x + 1) y
      let h₂ := ih (x - 1) y
      let h₃ := ih x (y + 1)
      let h₄ := ih x (y - 1)
      infer_instance
    · infer_instance

/-- The killed recurrence counts actual direction choices with no weight or
sign attached. In particular, its initial and final vertices must be inside. -/
theorem card_walk (a b : ℤ) (n : ℕ) (x y : ℤ) :
    (Nat.card (Walk a b n x y) : ℤ) = killed (delta a b) n x y := by
  induction n generalizing x y with
  | zero =>
    by_cases hi : inside x y
    · by_cases he : x = a ∧ y = b
      · rw [Walk, if_pos ⟨hi, he⟩, killed, if_pos hi, delta, if_pos he]
        simp
      · rw [Walk, if_neg (fun h => he h.2), killed, if_pos hi, delta, if_neg he]
        simp
    · rw [Walk, if_neg (fun h => hi h.1), killed, if_neg hi]
      simp
  | succ n ih =>
    by_cases hi : inside x y
    · rw [Walk, if_pos hi, killed, if_pos hi]
      simp only [Nat.card_sum, Nat.cast_add, step, ih]
    · rw [Walk, if_neg hi, killed, if_neg hi]
      simp

/-- Catalan determinant as the cardinality of an explicit type of paths. -/
theorem card_return_walk (n : ℕ) :
    (Nat.card (Walk 2 1 (2 * n) 2 1) : ℤ) =
      (catalan n : ℤ) * catalan (n + 2) - (catalan (n + 1) : ℤ)^2 :=
  (card_walk 2 1 (2 * n) 2 1).trans (octant_return_catalan n)

/-- A Young shape of at most two rows, allowing empty trailing rows. -/
abbrev TwoRowShape := {p : ℕ × ℕ // p.2 ≤ p.1}

abbrev ChamberPoint := {p : ℤ × ℤ // inside p.1 p.2}

/-- Shifting the rows by `(2,1)` turns the weak inequalities on lengths
into the strict inequalities of the chamber. -/
def twoRowEquiv : TwoRowShape ≃ ChamberPoint where
  toFun s := ⟨((s.val.1 : ℤ) + 2, (s.val.2 : ℤ) + 1), by
    have hs := s.property
    change 0 < (s.val.2 : ℤ) + 1 ∧ (s.val.2 : ℤ) + 1 < (s.val.1 : ℤ) + 2
    omega⟩
  invFun p := ⟨((p.val.1 - 2).toNat, (p.val.2 - 1).toNat), by
    have ⟨hy, hxy⟩ := p.property
    change (p.val.2 - 1).toNat ≤ (p.val.1 - 2).toNat
    omega⟩
  left_inv s := by
    apply Subtype.ext
    apply Prod.ext
    · change ((s.val.1 : ℤ) + 2 - 2).toNat = s.val.1
      omega
    · change ((s.val.2 : ℤ) + 1 - 1).toNat = s.val.2
      omega
  right_inv p := by
    have ⟨hy, hxy⟩ := p.property
    apply Subtype.ext
    apply Prod.ext
    · change (↑(p.val.1 - 2).toNat : ℤ) + 2 = p.val.1
      omega
    · change (↑(p.val.2 - 1).toNat : ℤ) + 1 = p.val.2
      omega

/-- Adding or deleting one box of a two-row Young shape. -/
def ShapeStep (s t : TwoRowShape) : Prop :=
  (t.val.1 = s.val.1 + 1 ∧ t.val.2 = s.val.2) ∨
  (s.val.1 = t.val.1 + 1 ∧ t.val.2 = s.val.2) ∨
  (t.val.1 = s.val.1 ∧ t.val.2 = s.val.2 + 1) ∨
  (t.val.1 = s.val.1 ∧ s.val.2 = t.val.2 + 1)

/-- Legal box changes become exactly the four lattice steps between
chamber points. -/
theorem shapeStep_iff (s t : TwoRowShape) :
    ShapeStep s t ↔
      ((twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 + 1 ∧
        (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2) ∨
      ((twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 - 1 ∧
        (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2) ∨
      ((twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 ∧
        (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 + 1) ∨
      ((twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 ∧
        (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 - 1) := by
  simp only [ShapeStep, twoRowEquiv, Equiv.coe_fn_mk]
  omega

/-- The four predecessor choices at an interior vertex. -/
abbrev Predecessors (a b : ℤ) (k : ℕ) (x y : ℤ) :=
  ((Walk a b k (x + 1) y ⊕ Walk a b k (x - 1) y) ⊕
    Walk a b k x (y + 1)) ⊕ Walk a b k x (y - 1)

def walkSuccEquiv (a b : ℤ) (k : ℕ) (x y : ℤ) (h : inside x y) :
    Walk a b (k + 1) x y ≃ Predecessors a b k x y :=
  Equiv.cast (by rw [Walk,if_pos h])

/-- The vertices of a walk, listing the final vertex first and following
the predecessor choices. -/
noncomputable def walkVertices (a b : ℤ) : (k : ℕ) → (x y : ℤ) → Walk a b k x y → List (ℤ × ℤ)
  | 0, x, y, _ => [(x,y)]
  | k + 1, x, y, w =>
    (x,y) :: if h : inside x y then
      match walkSuccEquiv a b k x y h w with
      | .inl (.inl (.inl v)) => walkVertices a b k (x + 1) y v
      | .inl (.inl (.inr v)) => walkVertices a b k (x - 1) y v
      | .inl (.inr v) => walkVertices a b k x (y + 1) v
      | .inr v => walkVertices a b k x (y - 1) v
    else []

theorem walkVertices_head {a b : ℤ} {k : ℕ} {x y : ℤ} (w : Walk a b k x y) :
    (walkVertices a b k x y w).head? = some (x,y) := by
  cases k <;> rw [walkVertices] <;> rfl

theorem walkVertices_isInjective (a b : ℤ) (k : ℕ) (x y : ℤ) :
    Function.Injective (walkVertices a b k x y) := by
  induction k generalizing x y with
  | zero =>
    intro u v _
    have hsub : Subsingleton (Walk a b 0 x y) := by rw [Walk]; split <;> infer_instance
    exact hsub.elim u v
  | succ k ih =>
    intro u v he
    by_cases hi : inside x y
    · let e := walkSuccEquiv a b k x y hi
      apply e.injective
      have ht := congrArg List.tail he
      simp only [walkVertices, List.tail_cons, dif_pos hi] at ht
      change (match e u with
        | .inl (.inl (.inl w)) => walkVertices a b k (x + 1) y w
        | .inl (.inl (.inr w)) => walkVertices a b k (x - 1) y w
        | .inl (.inr w) => walkVertices a b k x (y + 1) w
        | .inr w => walkVertices a b k x (y - 1) w) =
        (match e v with
        | .inl (.inl (.inl w)) => walkVertices a b k (x + 1) y w
        | .inl (.inl (.inr w)) => walkVertices a b k (x - 1) y w
        | .inl (.inr w) => walkVertices a b k x (y + 1) w
        | .inr w => walkVertices a b k x (y - 1) w) at ht
      rcases hu : e u with ((u' | u') | u') | u' <;>
        rcases hv : e v with ((v' | v') | v') | v'
      all_goals
        simp only [hu,hv] at ht
        first
        | simp only [Sum.inl.injEq,Sum.inr.injEq]
          exact ih _ _ ht
        | have hh := congrArg List.head? ht
          simp only [walkVertices_head, Option.some.injEq, Prod.mk.injEq] at hh
          omega
    · have he : Walk a b (k + 1) x y = Empty := by rw [Walk,if_neg hi]
      exact (cast he u).elim


end MathToolbox.Octant


namespace MathToolbox.RowInsertion

/-- Replace the first larger entry and carry it to the next row.
If there is no larger entry, append the incoming label. -/
def bump (x : ℕ) : List ℕ → List ℕ × Option ℕ
  | [] => ([x], none)
  | a :: as =>
    if x < a then (x :: as, some a)
    else
      let r := bump x as
      (a :: r.1, r.2)

def restrict (k : ℕ) (r : List ℕ) : List ℕ := r.filter (· ≤ k)

/-- Restricting the bumped entry discards it when it is above the cutoff. -/
def restrictCarry (k : ℕ) : Option ℕ → Option ℕ
  | none => none
  | some a => if a ≤ k then some a else none

/-- An entry above the cutoff cannot alter the restricted row or pass
a surviving label on to the next row. -/
theorem bump_restrict_of_lt {k x : ℕ} (h : k < x) (r : List ℕ) :
    (restrict k (bump x r).1, restrictCarry k (bump x r).2) =
      (restrict k r, none) := by
  induction r with
  | nil => simp [bump, restrict, restrictCarry, Nat.not_le_of_lt h]
  | cons a as ih =>
    by_cases hxa : x < a
    · have hka : k < a := h.trans hxa
      simp [bump, restrict, restrictCarry, hxa, Nat.not_le_of_lt h, Nat.not_le_of_lt hka]
    · have h₁ : (bump x as).1.filter (· ≤ k) = as.filter (· ≤ k) :=
        congrArg Prod.fst ih
      have h₂ : restrictCarry k (bump x as).2 = none := congrArg Prod.snd ih
      by_cases ha : a ≤ k <;> simp [bump, hxa, restrict, ha, h₁, h₂]

/-- For a surviving input, insertion into a sorted row commutes with
restricting row labels and the outgoing carry. -/
theorem bump_restrict_of_le {k x : ℕ} (h : x ≤ k) (r : List ℕ)
    (hs : r.Pairwise (· ≤ ·)) :
    (restrict k (bump x r).1, restrictCarry k (bump x r).2) =
      bump x (restrict k r) := by
  induction r with
  | nil => simp [bump, restrict, restrictCarry, h]
  | cons a as ih =>
    by_cases hxa : x < a
    · by_cases ha : a ≤ k
      · simp [bump, restrict, restrictCarry, hxa, h, ha]
      · have hf : restrict k as = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro b hb
          have hab := (List.pairwise_cons.mp hs).1 b hb
          intro hp
          have hbk : b ≤ k := of_decide_eq_true hp
          omega
        simp [bump, hxa, restrictCarry, restrict, h, ha, show as.filter (· ≤ k) = [] from hf]
    · have ha : a ≤ k := (Nat.le_of_not_gt hxa).trans h
      have eq := ih (List.pairwise_cons.mp hs).2
      have h₁ : (bump x as).1.filter (· ≤ k) = (bump x (restrict k as)).1 :=
        congrArg Prod.fst eq
      have h₂ : restrictCarry k (bump x as).2 = (bump x (restrict k as)).2 :=
        congrArg Prod.snd eq
      have hr : restrict k (a :: as) = a :: restrict k as := by simp [restrict, ha]
      rw [hr, bump, if_neg hxa, bump, if_neg hxa]
      simp [restrict, ha, h₁, h₂]

/-- Insert through a fixed number of rows, exposing the final carry. `none`
leaves all remaining rows alone. Empty rows are retained. -/
def push : Option ℕ → List (List ℕ) → List (List ℕ) × Option ℕ
  | incoming, [] => ([], incoming)
  | none, row :: rows => (row :: rows, none)
  | some x, row :: rows =>
    let r := bump x row
    let s := push r.2 rows
    (r.1 :: s.1, s.2)

/-- Label restriction commutes with an entire pass through sorted rows.
This does not require column conditions or a fixed number of rows. -/
theorem push_restrict (k : ℕ) (incoming : Option ℕ) (rows : List (List ℕ))
    (hs : ∀ r ∈ rows, r.Pairwise (· ≤ ·)) :
    ((push incoming rows).1.map (restrict k), restrictCarry k (push incoming rows).2) =
      push (restrictCarry k incoming) (rows.map (restrict k)) := by
  induction rows generalizing incoming with
  | nil => rfl
  | cons row rows ih =>
    have hsort := hs row (by simp)
    have htail : ∀ r ∈ rows, r.Pairwise (· ≤ ·) :=
      fun r hr => hs r (by simp [hr])
    cases incoming with
    | none => rfl
    | some x =>
      have hp := ih (bump x row).2 htail
      by_cases hx : x ≤ k
      · have hb := bump_restrict_of_le hx row hsort
        have hc : restrictCarry k (some x) = some x := if_pos hx
        simp only [hc, push, List.map_cons]
        rw [show (bump x (restrict k row)).1 = restrict k (bump x row).1 from
            (congrArg Prod.fst hb).symm,
          show (bump x (restrict k row)).2 = restrictCarry k (bump x row).2 from
            (congrArg Prod.snd hb).symm,
          ← hp]
      · have hb := bump_restrict_of_lt (Nat.lt_of_not_ge hx) row
        have hc : restrictCarry k (some x) = none := if_neg hx
        simp only [hc, push, List.map_cons]
        have hp' : ((push (bump x row).2 rows).1.map (restrict k),
            restrictCarry k (push (bump x row).2 rows).2) = (rows.map (restrict k), none) := by
          rw [hp, show restrictCarry k (bump x row).2 = none from congrArg Prod.snd hb]
          cases rows <;> rfl
        rw [show restrict k (bump x row).1 = restrict k row from congrArg Prod.fst hb,
          show (push (bump x row).2 rows).1.map (restrict k) = rows.map (restrict k) from
            congrArg Prod.fst hp',
          show restrictCarry k (push (bump x row).2 rows).2 = none from congrArg Prod.snd hp']

/-- Replace the rightmost entry strictly smaller than the returning carry. -/
def unbump (y : ℕ) : List ℕ → Option (List ℕ × ℕ)
  | [] => none
  | a :: as =>
    match unbump y as with
    | some (r, x) => some (a :: r, x)
    | none => if a < y then some (y :: as, a) else none

theorem unbump_eq_none (y : ℕ) (r : List ℕ) :
    unbump y r = none ↔ ∀ a ∈ r, y ≤ a := by
  induction r with
  | nil => simp [unbump]
  | cons a as ih =>
    cases ht : unbump y as with
    | none =>
      have hall := ih.mp ht
      by_cases ha : a < y
      · simp [unbump, ht, ha, Nat.not_le_of_lt ha]
      · simpa [unbump, ht, ha, Nat.le_of_not_gt ha] using hall
    | some p =>
      have hall : ¬∀ b ∈ as, y ≤ b := by
        intro h
        simpa [ht] using ih.mpr h
      rcases p with ⟨s, x⟩
      simp [unbump, ht, hall]

/-- A bumped label is sufficient to recover the previous sorted row and
its incoming label. -/
theorem unbump_of_bump {r s : List ℕ} {x y : ℕ}
    (hs : r.Pairwise (· ≤ ·)) (h : bump x r = (s, some y)) :
    unbump y s = some (r, x) := by
  induction r generalizing s with
  | nil => simp [bump] at h
  | cons a as ih =>
    by_cases ha : x < a
    · simp only [bump, if_pos ha, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hn : unbump a as = none := (unbump_eq_none a as).mpr (List.pairwise_cons.mp hs).1
      simp [unbump, hn, ha]
    · rcases ht : bump x as with ⟨t, c⟩
      simp only [bump, if_neg ha, ht, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hu := ih (List.pairwise_cons.mp hs).2 ht
      simp [unbump, hu]

/-- When there is no carry, the new entry is at the end of the row. -/
theorem bump_eq_append {r s : List ℕ} {x : ℕ} (h : bump x r = (s, none)) :
    s = r ++ [x] := by
  induction r generalizing s with
  | nil => simpa [bump, eq_comm] using h
  | cons a as ih =>
    by_cases ha : x < a
    · simp [bump, ha] at h
    · rcases ht : bump x as with ⟨t, c⟩
      simp only [bump, if_neg ha, ht, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [ih ht]

private theorem unbump_mem {y x : ℕ} {s r : List ℕ} (h : unbump y s = some (r, x)) :
    x ∈ s := by
  induction s generalizing r x with
  | nil => simp [unbump] at h
  | cons a as ih =>
    cases ht : unbump y as with
    | none =>
      by_cases ha : a < y
      · simp [unbump, ht, ha] at h
        simp [← h.2]
      · simp [unbump, ht, ha] at h
    | some p =>
      rcases p with ⟨t, z⟩
      simp only [unbump, ht, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact List.mem_cons_of_mem _ (ih ht)

/-- Re-inserting a label recovered from a sorted row gives the same row and
returns the original carry. -/
theorem bump_of_unbump {s r : List ℕ} {x y : ℕ}
    (hs : s.Pairwise (· ≤ ·)) (h : unbump y s = some (r, x)) :
    bump x r = (s, some y) := by
  induction s generalizing r x with
  | nil => simp [unbump] at h
  | cons a as ih =>
    cases ht : unbump y as with
    | none =>
      by_cases ha : a < y
      · simp only [unbump, ht, if_pos ha, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [bump, ha]
      · simp [unbump, ht, ha] at h
    | some p =>
      rcases p with ⟨t, z⟩
      simp only [unbump, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have haz := (List.pairwise_cons.mp hs).1 z (unbump_mem ht)
      simp [bump, Nat.not_lt_of_ge haz, ih (List.pairwise_cons.mp hs).2 ht]

/-- Undo a pass that ended by adding a box to row `i` (counted from zero).
First remove that row's last label, then reverse the bumps above it. -/
def unpushAt : ℕ → List (List ℕ) → Option (List (List ℕ) × ℕ)
  | _, [] => none
  | 0, row :: rows => row.getLast?.map fun x => (row.dropLast :: rows, x)
  | i + 1, row :: rows => do
    let (rest, y) ← unpushAt i rows
    let (prev, x) ← unbump y row
    return (prev :: rest, x)

/-- Forward insertion together with the index of the row where it appends.
Failure denotes exhaustion of the supplied rows. -/
def pushWithIndex (x : ℕ) : List (List ℕ) → Option (List (List ℕ) × ℕ)
  | [] => none
  | row :: rows =>
    let (next, carry) := bump x row
    match carry with
    | none => some (next :: rows, 0)
    | some y => (pushWithIndex y rows).map fun (rest, i) => (next :: rest, i + 1)

/-- The index of the added box and the resulting rows recover the whole
input to a successful insertion. -/
theorem unpushAt_of_pushWithIndex {rows out : List (List ℕ)} {x i : ℕ}
    (hs : ∀ r ∈ rows, r.Pairwise (· ≤ ·))
    (h : pushWithIndex x rows = some (out, i)) :
    unpushAt i out = some (rows, x) := by
  induction rows generalizing x i out with
  | nil => simp [pushWithIndex] at h
  | cons row rows ih =>
    rcases hr : bump x row with ⟨next, carry⟩
    cases carry with
    | none =>
      simp only [pushWithIndex, hr, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [bump_eq_append hr]
      simp [unpushAt]
    | some y =>
      cases ht : pushWithIndex y rows with
      | none => simp [pushWithIndex, hr, ht] at h
      | some p =>
        rcases p with ⟨rest, j⟩
        simp only [pushWithIndex, hr, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hu := unbump_of_bump (hs row (by simp)) hr
        have hp := ih (fun r hm => hs r (by simp [hm])) ht
        simp [unpushAt, hp, hu]

/-- The output row and carry together preserve the multiset of labels
in the input row plus the inserted label. -/
theorem bump_perm (x : ℕ) (r : List ℕ) :
    List.Perm (x :: r) ((bump x r).1 ++ (bump x r).2.toList) := by
  induction r with
  | nil => simp [bump]
  | cons a as ih =>
    by_cases ha : x < a
    · rw [bump, if_pos ha]
      exact ((List.perm_append_singleton a as).symm).cons x
    · simpa [bump, ha] using (List.Perm.swap a x as).trans (ih.cons a)

private theorem bump_append_of_le (r : List ℕ) (x : ℕ) (h : ∀ a ∈ r, a ≤ x) :
    bump x r = (r ++ [x], none) := by
  induction r with
  | nil => rfl
  | cons a as ih =>
    have ha := h a (by simp)
    simp [bump, Nat.not_lt_of_ge ha, ih (fun v hv => h v (by simp [hv]))]

/-- A successful reverse insertion in sorted rows is recovered by inserting
the extracted label; the appended row is exactly the specified one. -/
theorem pushWithIndex_of_unpushAt {out rows : List (List ℕ)} {x i : ℕ}
    (hs : ∀ r ∈ out, r.Pairwise (· ≤ ·))
    (h : unpushAt i out = some (rows, x)) :
    pushWithIndex x rows = some (out, i) := by
  induction out generalizing i rows x with
  | nil => simp [unpushAt] at h
  | cons row tail ih =>
    have hrow := hs row (by simp)
    have htail : ∀ r ∈ tail, r.Pairwise (· ≤ ·) := fun r hr => hs r (by simp [hr])
    cases i with
    | zero =>
      cases hl : row.getLast? with
      | none => simp [unpushAt, hl] at h
      | some z =>
        simp only [unpushAt, hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have he : row.dropLast ++ [z] = row :=
          List.dropLast_append_getLast? z (by simp [hl])
        have hle : ∀ a ∈ row.dropLast, a ≤ z := by
          rw [← he] at hrow
          intro a ha
          exact (List.pairwise_append.mp hrow).2.2 a ha z (by simp)
        simp [pushWithIndex, bump_append_of_le _ _ hle, he]
    | succ j =>
      cases ht : unpushAt j tail with
      | none => simp [unpushAt, ht] at h
      | some p =>
        rcases p with ⟨rest, y⟩
        cases hr : unbump y row with
        | none => simp [unpushAt, ht, hr] at h
        | some q =>
          rcases q with ⟨prev, z⟩
          simp [unpushAt, ht, hr] at h
          obtain ⟨rfl, rfl⟩ := h
          simp [pushWithIndex, bump_of_unbump hrow hr, ih htail ht]

theorem lt_of_bump_carry {x y : ℕ} {row : List ℕ}
    (h : (bump x row).2 = some y) : x < y := by
  induction row with
  | nil => simp [bump] at h
  | cons a as ih =>
    by_cases ha : x < a
    · have hay : a = y := by simpa [bump, ha] using h
      exact hay ▸ ha
    · exact ih (by simpa [bump, ha] using h)

/-- A lower row fits under the upper row and is strictly larger in every
column it occupies. -/
inductive Columns : List ℕ → List ℕ → Prop
  | nil (upper) : Columns upper []
  | cons {a b upper lower} : a < b → Columns upper lower →
      Columns (a :: upper) (b :: lower)

/-- Changing just the upper row is safe: entries can only decrease in
previously occupied columns, and the upper row cannot get shorter. -/
theorem columns_bump_top {upper lower : List ℕ} (hc : Columns upper lower) (x : ℕ) :
    Columns (bump x upper).1 lower := by
  induction hc with
  | nil upper => exact Columns.nil _
  | @cons a b upper lower hab hc ih =>
    by_cases hx : x < a
    · simpa [bump, hx] using Columns.cons (hx.trans hab) hc
    · simpa [bump, hx] using Columns.cons hab ih

/-- A carry passed from the upper row into the lower row preserves both
the shape inequality and strict columns. No row-sortedness hypothesis is
needed for this local compatibility statement. -/
theorem columns_bump_pair {upper lower : List ℕ} (hc : Columns upper lower)
    {x y : ℕ} (hy : (bump x upper).2 = some y) :
    Columns (bump x upper).1 (bump y lower).1 := by
  induction hc with
  | nil upper =>
    cases upper with
    | nil => simp [bump] at hy
    | cons a as =>
      by_cases hx : x < a
      · have hay : a = y := by simpa [bump, hx] using hy
        simpa [bump, hx] using Columns.cons (hay ▸ hx) (Columns.nil as)
      · have hxy := lt_of_bump_carry hy
        simpa [bump, hx] using
          Columns.cons ((Nat.le_of_not_gt hx).trans_lt hxy) (Columns.nil (bump x as).1)
  | @cons a b upper lower hab hc ih =>
    by_cases hx : x < a
    · have hay : a = y := by simpa [bump, hx] using hy
      subst y
      simpa [bump, hx, hab] using Columns.cons hx hc
    · have ht : (bump x upper).2 = some y := by simpa [bump, hx] using hy
      by_cases hb : y < b
      · have hay := (Nat.le_of_not_gt hx).trans_lt (lt_of_bump_carry ht)
        simpa [bump, hx, hb] using Columns.cons hay (columns_bump_top hc x)
      · simpa [bump, hx, hb] using Columns.cons hab (ih ht)

/-- A carry keeps the row length; an append grows the row by one. -/
theorem bump_length (x : ℕ) (row : List ℕ) :
    (bump x row).1.length = row.length + (if (bump x row).2.isSome then 0 else 1) := by
  induction row with
  | nil => rfl
  | cons a as ih =>
    by_cases ha : x < a
    · simp [bump, ha]
    · simp only [bump, if_neg ha, List.length_cons]
      omega

/-- Inserting a fresh label into a strictly increasing row preserves its
strict order. -/
theorem bump_strict (x : ℕ) (row : List ℕ) (hs : row.Pairwise (· < ·))
    (hx : x ∉ row) : (bump x row).1.Pairwise (· < ·) := by
  induction row with
  | nil => simp [bump]
  | cons a as ih =>
    obtain ⟨ha, htail⟩ := List.pairwise_cons.mp hs
    have hne : x ≠ a := fun h => hx (by simp [h])
    have hn : x ∉ as := fun h => hx (List.mem_cons_of_mem _ h)
    by_cases hxa : x < a
    · rw [bump, if_pos hxa, List.pairwise_cons]
      exact ⟨fun b hb => hxa.trans (ha b hb), htail⟩
    · rw [bump, if_neg hxa, List.pairwise_cons]
      refine ⟨fun b hb => ?_, ih htail hn⟩
      have hmem : b ∈ x :: as := (bump_perm x as).mem_iff.mpr
        (List.mem_append_left _ hb)
      rcases List.mem_cons.mp hmem with rfl | h
      · omega
      · exact ha b h

/-- All adjacent rows of the array obey the partition shape and column order. -/
def ColumnOrdered : List (List ℕ) → Prop
  | [] | [_] => True
  | a :: b :: rows => Columns a b ∧ ColumnOrdered (b :: rows)

/-- A full insertion pass preserves the partition shape and strict columns,
even if the supplied rows are exhausted and a carry is returned. -/
theorem push_columnOrdered (incoming : Option ℕ) (rows : List (List ℕ))
    (hs : ColumnOrdered rows) : ColumnOrdered (push incoming rows).1 := by
  induction rows generalizing incoming with
  | nil => exact True.intro
  | cons a tail ih =>
    cases incoming with
    | none => exact hs
    | some x =>
      cases tail with
      | nil => simp [push, ColumnOrdered]
      | cons b tail =>
        obtain ⟨hab, ht⟩ := hs
        cases hc : (bump x a).2 with
        | none =>
          simpa [push, hc, ColumnOrdered] using And.intro (columns_bump_top hab x) ht
        | some y =>
          have hr := ih (some y) ht
          have hpair := columns_bump_pair hab hc
          simpa [push, hc, ColumnOrdered] using And.intro hpair hr

def growRow : ℕ → List ℕ → List ℕ
  | _, [] => []
  | 0, a :: as => (a + 1) :: as
  | i + 1, a :: as => a :: growRow i as

/-- Indexed insertion reports the same row array as the ordinary pass,
and has no remaining carry after a successful append. -/
theorem push_of_pushWithIndex {rows out : List (List ℕ)} {x i : ℕ}
    (h : pushWithIndex x rows = some (out, i)) :
    push (some x) rows = (out, none) := by
  induction rows generalizing x i out with
  | nil => simp [pushWithIndex] at h
  | cons row tail ih =>
    rcases hb : bump x row with ⟨r, c⟩
    cases c with
    | none =>
      simp only [pushWithIndex, hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      cases tail <;> simp [push, hb]
    | some y =>
      cases ht : pushWithIndex y tail with
      | none => simp [pushWithIndex, hb, ht] at h
      | some p =>
        rcases p with ⟨rest, j⟩
        simp only [pushWithIndex, hb, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        simp [push, hb, ih ht]

theorem pushWithIndex_columnOrdered {rows out : List (List ℕ)} {x i : ℕ}
    (hs : ColumnOrdered rows) (h : pushWithIndex x rows = some (out, i)) :
    ColumnOrdered out := by
  have hp := push_columnOrdered (some x) rows hs
  rwa [push_of_pushWithIndex h] at hp

/-- If the rows are strictly increasing and the tableau's labels are
distinct, a fresh insertion preserves all strict row orders. -/
theorem push_strict (incoming : Option ℕ) (rows : List (List ℕ))
    (hs : ∀ r ∈ rows, r.Pairwise (· < ·))
    (hn : (incoming.toList ++ rows.flatten).Nodup) :
    ∀ r ∈ (push incoming rows).1, r.Pairwise (· < ·) := by
  induction rows generalizing incoming with
  | nil => simp [push]
  | cons row rest ih =>
    cases incoming with
    | none => exact hs
    | some x =>
      have hrow := hs row (by simp)
      have hrest : ∀ r ∈ rest, r.Pairwise (· < ·) := fun r hr => hs r (by simp [hr])
      change (x :: (row ++ rest.flatten)).Nodup at hn
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      have hxrow : x ∉ row := fun hh => hx (List.mem_append_left _ hh)
      have hb := bump_strict x row hrow hxrow
      have hnodup : ((bump x row).2.toList ++ rest.flatten).Nodup := by
        cases hc : (bump x row).2 with
        | none => simpa [hc] using (List.nodup_append.mp hn).2.1
        | some y =>
          have hy' : y ∈ (bump x row).1 ++ (bump x row).2.toList := by simp [hc]
          have hy : y ∈ row := by
            rcases List.mem_cons.mp ((bump_perm x row).mem_iff.mpr hy') with he | he
            · have hlt := lt_of_bump_carry hc
              omega
            · exact he
          have hnot : y ∉ rest.flatten := fun hm => (List.nodup_append.mp hn).2.2 y hy y hm rfl
          simpa [hc, List.nodup_cons, hnot] using (List.nodup_append.mp hn).2.1
      have ht := ih (bump x row).2 hrest hnodup
      intro r hr
      simp only [push, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact hb
      · exact ht r hr

/-- A full pass preserves all labels, counting an unplaced final carry
as part of the output. -/
theorem push_perm (incoming : Option ℕ) (rows : List (List ℕ)) :
    List.Perm (incoming.toList ++ rows.flatten)
      ((push incoming rows).1.flatten ++ (push incoming rows).2.toList) := by
  induction rows generalizing incoming with
  | nil => simp [push]
  | cons row rest ih =>
    cases incoming with
    | none => simp [push]
    | some x =>
      have h₁ := (bump_perm x row).append_right rest.flatten
      have h₂ := (ih (bump x row).2).append_left (bump x row).1
      rw [List.append_assoc] at h₁
      simpa only [push, Option.toList_some, List.singleton_append, List.flatten_cons,
        List.cons_append, List.nil_append, List.append_assoc] using h₁.trans h₂

/-- A successful insertion adds exactly one box, at the index it reports. -/
theorem pushWithIndex_shape {rows out : List (List ℕ)} {x i : ℕ}
    (h : pushWithIndex x rows = some (out, i)) :
    i < rows.length ∧ out.map List.length = growRow i (rows.map List.length) := by
  induction rows generalizing x i out with
  | nil => simp [pushWithIndex] at h
  | cons row tail ih =>
    rcases hb : bump x row with ⟨r, c⟩
    have hlen := bump_length x row
    rw [hb] at hlen
    cases c with
    | none =>
      simp only [pushWithIndex, hb, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [growRow, hlen]
    | some y =>
      cases ht : pushWithIndex y tail with
      | none => simp [pushWithIndex, hb, ht] at h
      | some p =>
        rcases p with ⟨rest, j⟩
        simp only [pushWithIndex, hb, ht, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have htail := ih ht
        simp [growRow, hlen, htail.1, htail.2]

/-- A reverse step takes one label out of a row. It either deletes
the last cell or replaces the label with a larger one. -/
inductive ReverseCell : ℕ → List ℕ → List ℕ → Prop
  | last (x) : ReverseCell x [x] []
  | replace {x y tail} : x < y → ReverseCell x (x :: tail) (y :: tail)
  | keep (a) {x row new} : ReverseCell x row new →
      ReverseCell x (a :: row) (a :: new)

theorem reverseCell_dropLast {r : List ℕ} {x : ℕ} (h : r.getLast? = some x) :
    ReverseCell x r r.dropLast := by
  have he : r.dropLast ++ [x] = r := List.dropLast_append_getLast? x (by simp [h])
  have aux (t : List ℕ) : ReverseCell x (t ++ [x]) t := by
    induction t with
    | nil => exact ReverseCell.last x
    | cons a t ih => exact ReverseCell.keep a ih
  simpa only [he] using aux r.dropLast

/-- Reverse bumping always replaces exactly one cell by a larger label. -/
theorem reverseCell_of_unbump {y x : ℕ} {r s : List ℕ}
    (h : unbump y r = some (s, x)) : ReverseCell x r s := by
  induction r generalizing s x with
  | nil => simp [unbump] at h
  | cons a as ih =>
    cases ht : unbump y as with
    | none =>
      by_cases ha : a < y
      · simp only [unbump, ht, if_pos ha, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ReverseCell.replace ha
      · simp [unbump, ht, ha] at h
    | some p =>
      rcases p with ⟨t, z⟩
      simp only [unbump, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ReverseCell.keep a (ih ht)

/-- If every existing lower entry exceeds the returning carry, changing
only the upper row by a reverse bump preserves strict columns. -/
theorem columns_unbump_above_large {upper lower new : List ℕ} {x y : ℕ}
    (hc : Columns upper lower) (hy : ∀ b ∈ lower, y < b)
    (h : unbump y upper = some (new, x)) : Columns new lower := by
  induction hc generalizing new x with
  | nil => exact Columns.nil _
  | @cons a b upper lower hab hc ih =>
    cases ht : unbump y upper with
    | none =>
      by_cases ha : a < y
      · simp only [unbump, ht, if_pos ha, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Columns.cons (hy b (by simp)) hc
      · simp [unbump, ht, ha] at h
    | some p =>
      rcases p with ⟨t, z⟩
      simp only [unbump, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact Columns.cons hab (ih (fun b hb => hy b (List.mem_cons_of_mem _ hb)) ht)

/-- When the lower row removes or increases a cell, its old label can
always be reverse bumped into the upper row. The resulting columns remain
strict. The new carry is itself the old label of a changed upper cell. -/
theorem columns_unbump_pair {upper lower next : List ℕ} {y : ℕ}
    (h : ReverseCell y lower next)
    (hc : Columns upper lower) (hs : lower.Pairwise (· < ·)) :
    ∃ new x, unbump y upper = some (new, x) ∧ Columns new next ∧ ReverseCell x upper new := by
  induction h generalizing upper with
  | last y =>
    cases hc with
    | @cons a b up lo hab ht =>
      cases ht' : unbump y up with
      | none =>
        exact ⟨y :: up, a, by simp [unbump, ht', hab], Columns.nil _, ReverseCell.replace hab⟩
      | some p =>
        rcases p with ⟨t, x⟩
        exact ⟨a :: t, x, by simp [unbump, ht'], Columns.nil _,
          ReverseCell.keep a (reverseCell_of_unbump ht')⟩
  | @replace y z tail hyz =>
    cases hc with
    | @cons a b up lo hab ht =>
      cases ht' : unbump y up with
      | none =>
        exact ⟨y :: up, a, by simp [unbump, ht', hab], Columns.cons hyz ht,
          ReverseCell.replace hab⟩
      | some p =>
        rcases p with ⟨t, x⟩
        have ht'' := columns_unbump_above_large ht (List.pairwise_cons.mp hs).1 ht'
        exact ⟨a :: t, x, by simp [unbump, ht'], Columns.cons (hab.trans hyz) ht'',
          ReverseCell.keep a (reverseCell_of_unbump ht')⟩
  | @keep b y lo next h ih =>
    cases hc with
    | @cons a _ up _ hab ht =>
      obtain ⟨t, x, he, hcol, hw⟩ := ih ht (List.pairwise_cons.mp hs).2
      exact ⟨a :: t, x, by simp [unbump, he], Columns.cons hab hcol, ReverseCell.keep a hw⟩

theorem columns_dropLast_top {upper lower : List ℕ} (hs : Columns upper lower)
    (hlen : lower.length ≤ upper.dropLast.length) : Columns upper.dropLast lower := by
  induction hs with
  | nil => exact Columns.nil _
  | @cons a b upper lower hab ht ih =>
    cases upper with
    | nil => simp at hlen
    | cons c tail =>
      change Columns (a :: (c :: tail).dropLast) (b :: lower)
      apply Columns.cons hab
      apply ih
      change lower.length + 1 ≤ ((c :: tail).dropLast).length + 1 at hlen
      omega

/-- A legal corner removal must keep the row nonshorter than the next row.
The predicate refers to the originally supplied rows and a zero-based index. -/
def CornerAt : ℕ → List (List ℕ) → Prop
  | _, [] => False
  | 0, r :: rest => r ≠ [] ∧ ∀ s ∈ rest.head?, s.length ≤ r.dropLast.length
  | i + 1, _ :: rest => CornerAt i rest

/-- A legal outer corner always admits a reverse pass, and the resulting
array has the Young shape and strict columns. -/
theorem unpushAt_columnOrdered (i : ℕ) (row : List ℕ) (rest : List (List ℕ))
    (hc : CornerAt i (row :: rest)) (hcol : ColumnOrdered (row :: rest))
    (hrows : ∀ r ∈ row :: rest, r.Pairwise (· < ·)) :
    ∃ r tail x, unpushAt i (row :: rest) = some (r :: tail, x) ∧
      ColumnOrdered (r :: tail) ∧ ReverseCell x row r := by
  induction i generalizing row rest with
  | zero =>
    obtain ⟨hn, hbelow⟩ := hc
    cases hlast : row.getLast? with
    | none => exact (hn (by simpa using hlast)).elim
    | some x =>
      refine ⟨row.dropLast, rest, x, by simp [unpushAt, hlast], ?_, reverseCell_dropLast hlast⟩
      cases rest with
      | nil => exact True.intro
      | cons b rest =>
        exact ⟨columns_dropLast_top hcol.1 (hbelow b (by simp)), hcol.2⟩
  | succ i ih =>
    cases rest with
    | nil =>
      exfalso
      cases i <;> exact hc
    | cons lower rest =>
      have hbelow : ∀ r ∈ lower :: rest, r.Pairwise (· < ·) :=
        fun r hr => hrows r (List.mem_cons_of_mem _ hr)
      obtain ⟨b, tail, y, hpass, hnew, hcell⟩ := ih lower rest hc hcol.2 hbelow
      obtain ⟨a, x, hb, ha, hw⟩ := columns_unbump_pair hcell hcol.1 (hbelow lower (by simp))
      exact ⟨a, b :: tail, x, by simp [unpushAt, hpass, hb], ⟨ha, hnew⟩, hw⟩

/-- Reverse substitution preserves strict row order if the incoming
label was not already present in the row. -/
theorem unbump_strict {row new : List ℕ} {x y : ℕ}
    (hs : row.Pairwise (· < ·)) (hy : y ∉ row)
    (h : unbump y row = some (new, x)) : new.Pairwise (· < ·) := by
  induction row generalizing new x with
  | nil => simp [unbump] at h
  | cons a as ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hs
    have hy' : y ∉ as := fun he => hy (List.mem_cons_of_mem _ he)
    cases ht : unbump y as with
    | none =>
      by_cases hay : a < y
      · simp only [unbump, ht, if_pos hay, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        apply List.pairwise_cons.mpr ⟨?_, hs⟩
        intro b hb
        have hle := (unbump_eq_none y as).mp ht b hb
        have hne : y ≠ b := fun he => hy' (he ▸ hb)
        omega
      · simp [unbump, ht, hay] at h
    | some p =>
      rcases p with ⟨t, z⟩
      simp only [unbump, ht, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hsort : as.Pairwise (· ≤ ·) := hs.imp (fun h => h.le)
      have hb := bump_of_unbump hsort ht
      have hp := bump_perm z t
      rw [hb] at hp
      apply List.pairwise_cons.mpr ⟨?_, ih hs hy' ht⟩
      intro b hb'
      have he := hp.mem_iff.mp (List.mem_cons_of_mem _ hb')
      rcases List.mem_append.mp he with hm | hm
      · exact ha b hm
      · have heq : b = y := by simpa using hm
        have hzy := lt_of_bump_carry (congrArg Prod.snd hb)
        exact (ha z (unbump_mem ht)).trans (heq ▸ hzy)

/-- The extracted label together with the previous rows accounts for
exactly the original labels. -/
theorem unpushAt_perm {out rows : List (List ℕ)} {i x : ℕ}
    (hs : ∀ r ∈ out, r.Pairwise (· ≤ ·))
    (h : unpushAt i out = some (rows, x)) :
    List.Perm (x :: rows.flatten) out.flatten := by
  have hp := push_perm (some x) rows
  rw [push_of_pushWithIndex (pushWithIndex_of_unpushAt hs h)] at hp
  simpa using hp

/-- A successful reverse pass preserves all strict row orders when the
input has distinct labels across the entire array. -/
theorem unpushAt_strict {out rows : List (List ℕ)} {i x : ℕ}
    (hs : ∀ r ∈ out, r.Pairwise (· < ·)) (hn : out.flatten.Nodup)
    (h : unpushAt i out = some (rows, x)) :
    ∀ r ∈ rows, r.Pairwise (· < ·) := by
  induction out generalizing i rows x with
  | nil => simp [unpushAt] at h
  | cons row rest ih =>
    have hrow := hs row (by simp)
    have ht : ∀ b ∈ rest, b.Pairwise (· < ·) := fun b hb => hs b (by simp [hb])
    cases i with
    | zero =>
      cases hh : row.getLast? with
      | none => simp [unpushAt, hh] at h
      | some y =>
        simp only [unpushAt, hh, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hrow.sublist (List.dropLast_sublist _)
        · exact ht r hr
    | succ j =>
      cases hh : unpushAt j rest with
      | none => simp [unpushAt, hh] at h
      | some p =>
        rcases p with ⟨tail, y⟩
        cases hb : unbump y row with
        | none => simp [unpushAt, hh, hb] at h
        | some q =>
          rcases q with ⟨top, z⟩
          simp [unpushAt, hh, hb] at h
          obtain ⟨rfl, rfl⟩ := h
          have hp := unpushAt_perm (fun b hm => (ht b hm).imp (fun h => h.le)) hh
          have hm : y ∈ rest.flatten := hp.mem_iff.mp (by simp)
          change (row ++ rest.flatten).Nodup at hn
          have hd := List.nodup_append.mp hn
          have hy : y ∉ row := fun he => hd.2.2 y he y hm rfl
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · exact unbump_strict hrow hy hb
          · exact ih ht hd.2.1 hh r hr

/-- The usual tableau invariants follow together from a legal corner:
strict rows and columns, distinct labels, and one specified removed box. -/
theorem unpushAt_tableau (i : ℕ) (row : List ℕ) (rest : List (List ℕ))
    (hc : CornerAt i (row :: rest)) (hcol : ColumnOrdered (row :: rest))
    (hrows : ∀ r ∈ row :: rest, r.Pairwise (· < ·))
    (hn : (row :: rest).flatten.Nodup) :
    ∃ rows x, unpushAt i (row :: rest) = some (rows, x) ∧
      ColumnOrdered rows ∧ (∀ r ∈ rows, r.Pairwise (· < ·)) ∧
      List.Perm (x :: rows.flatten) (row :: rest).flatten ∧
      (i < rows.length ∧ (row :: rest).map List.length = growRow i (rows.map List.length)) := by
  obtain ⟨top, tail, x, he, hco, _⟩ := unpushAt_columnOrdered i row rest hc hcol hrows
  have hs : ∀ r ∈ row :: rest, r.Pairwise (· ≤ ·) :=
    fun r hr => (hrows r hr).imp (fun h => h.le)
  exact ⟨top :: tail, x, he, hco, unpushAt_strict hrows hn he, unpushAt_perm hs he,
    pushWithIndex_shape (pushWithIndex_of_unpushAt hs he)⟩


end MathToolbox.RowInsertion


namespace MathToolbox.Knuth

open scoped List

/-- Existence of a strictly decreasing subword of the specified length. -/
def HasDecreasing (n : ℕ) (word : List ℕ) : Prop :=
  ∃ w, w <+ word ∧ w.Pairwise (· > ·) ∧ w.length = n

/-- A local replacement preserves the length of any decreasing selection,
while keeping the labels inside its original range. -/
private def Refines (src dst : List ℕ) : Prop :=
  ∀ s, s <+ src → s.Pairwise (· > ·) →
    ∃ t, t <+ dst ∧ t.Pairwise (· > ·) ∧ t.length = s.length ∧
      (∀ a, (∀ b ∈ s, a > b) → ∀ b ∈ t, a > b) ∧
      (∀ a, (∀ b ∈ s, b > a) → ∀ b ∈ t, b > a)

private theorem keeps {s t : List ℕ} (hd : s.Pairwise (· > ·)) (h : s <+ t) :
    ∃ u, u <+ t ∧ u.Pairwise (· > ·) ∧ u.length = s.length ∧
      (∀ a, (∀ b ∈ s, a > b) → ∀ b ∈ u, a > b) ∧
      (∀ a, (∀ b ∈ s, b > a) → ∀ b ∈ u, b > a) :=
  ⟨s, h, hd, rfl, fun _ h => h, fun _ h => h⟩

private theorem replace_pair {a b c d : ℕ} {t : List ℕ}
    (hab : b ≤ d) (hcd : d < c) (hca : c ≤ a) (ht : [c, d] <+ t) :
    ∃ u, u <+ t ∧ u.Pairwise (· > ·) ∧ u.length = [a, b].length ∧
      (∀ k, (∀ v ∈ [a, b], k > v) → ∀ v ∈ u, k > v) ∧
      (∀ k, (∀ v ∈ [a, b], v > k) → ∀ v ∈ u, v > k) := by
  refine ⟨[c, d], ht, by simp [List.pairwise_cons, hcd], rfl, ?_, ?_⟩
  · intro k hk v hv
    have hka := hk a (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega
  · intro k hk v hv
    have hkb := hk b (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> omega

private theorem sublist_triple {s : List ℕ} {a b c : ℕ} (h : s <+ [a,b,c]) :
    s = [] ∨ s = [a] ∨ s = [b] ∨ s = [c] ∨ s = [a,b] ∨ s = [a,c] ∨
      s = [b,c] ∨ s = [a,b,c] := by
  simp only [List.sublist_cons_iff, List.sublist_nil] at h
  grind

private theorem left_forward {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    Refines [x, z, y] [z, x, y] := by
  intro s hs hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := sublist_triple hs
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega
  · simp [List.pairwise_cons] at hd
    omega
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega

private theorem left_backward {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    Refines [z, x, y] [x, z, y] := by
  intro s hs hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := sublist_triple hs
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · apply replace_pair (a := z) (b := x) (c := z) (d := y) <;>
      first | omega | (repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega
  · simp [List.pairwise_cons] at hd
    omega

private theorem right_forward {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    Refines [y, x, z] [y, z, x] := by
  intro s hs hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := sublist_triple hs
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega
  · simp [List.pairwise_cons] at hd
    omega
  · simp [List.pairwise_cons] at hd
    omega

private theorem right_backward {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    Refines [y, z, x] [y, x, z] := by
  intro s hs hd
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl := sublist_triple hs
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega
  · exact keeps hd (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · apply replace_pair (a := z) (b := x) (c := y) (d := x) <;>
      first | omega | (repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  · simp [List.pairwise_cons] at hd
    omega

private theorem refines_context {u v : List ℕ} (h : Refines u v) (pre post : List ℕ) :
    Refines (pre ++ u ++ post) (pre ++ v ++ post) := by
  intro w hw hd
  obtain ⟨m, r, rfl, hm, hr⟩ := List.sublist_append_iff.mp hw
  obtain ⟨l, s, rfl, hp, hs⟩ := List.sublist_append_iff.mp hm
  have hh := List.pairwise_append.mp hd
  have hk := List.pairwise_append.mp hh.1
  obtain ⟨t, ht, htd, htl, hhi, hlo⟩ := h s hs hk.2.1
  refine ⟨l ++ t ++ r, (hp.append ht).append hr, ?_, by simp [htl], ?_, ?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨List.pairwise_append.mpr ⟨hk.1, htd, ?_⟩, hh.2.1, ?_⟩
    · intro a ha
      exact hhi a (fun b hb => hk.2.2 a ha b hb)
    · intro a ha b hb
      rcases List.mem_append.mp ha with ha | ha
      · exact hh.2.2 a (List.mem_append_left _ ha) b hb
      · exact hlo b (fun c hc => hh.2.2 c (List.mem_append_right _ hc) b hb) a ha
  · intro a hb b hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hl | ht
      · exact hb b (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact hhi a (fun c hc => hb c (List.mem_append_left _ (List.mem_append_right _ hc))) b ht
    · exact hb b (List.mem_append_right _ hm)
  · intro a hb b hm
    rcases List.mem_append.mp hm with hm | hm
    · rcases List.mem_append.mp hm with hl | ht
      · exact hb b (List.mem_append_left _ (List.mem_append_left _ hl))
      · exact hlo a (fun c hc => hb c (List.mem_append_left _ (List.mem_append_right _ hc))) b ht
    · exact hb b (List.mem_append_right _ hm)

private theorem refines_trans {u v w : List ℕ} (h : Refines u v) (g : Refines v w) :
    Refines u w := by
  intro s hs hd
  obtain ⟨t, ht, htd, hl, hhi, hlo⟩ := h s hs hd
  obtain ⟨r, hr, hrd, hl', hhi', hlo'⟩ := g t ht htd
  exact ⟨r, hr, hrd, hl'.trans hl, fun a h => hhi' a (hhi a h),
    fun a h => hlo' a (hlo a h)⟩

private theorem refines_filterLE {u v : List ℕ} (h : Refines u v) (k : ℕ) :
    Refines (u.filter (· ≤ k)) (v.filter (· ≤ k)) := by
  intro s hs hd
  obtain ⟨t, ht, htd, hl, hhi, hlo⟩ := h s (hs.trans List.filter_sublist) hd
  have hbound : ∀ b ∈ s, k + 1 > b := by
    intro b hb
    have hle : b ≤ k := of_decide_eq_true (List.mem_filter.mp (hs.subset hb)).2
    omega
  have hf : t.filter (· ≤ k) = t := List.filter_eq_self.mpr fun b hb => by
    have hlt := hhi (k + 1) hbound b hb
    exact decide_eq_true (show b ≤ k by omega)
  exact ⟨t, hf ▸ ht.filter (· ≤ k), htd, hl, hhi, hlo⟩

/-- The same decreasing lengths can be witnessed in either word without
expanding the range of the chosen labels. -/
def DecEquivalent (u v : List ℕ) : Prop := Refines u v ∧ Refines v u

namespace DecEquivalent

theorem refl (u : List ℕ) : DecEquivalent u u :=
  ⟨fun _ hs hd => keeps hd hs, fun _ hs hd => keeps hd hs⟩

theorem symm {u v : List ℕ} (h : DecEquivalent u v) : DecEquivalent v u :=
  ⟨h.2, h.1⟩

theorem trans {u v w : List ℕ} (h : DecEquivalent u v) (g : DecEquivalent v w) :
    DecEquivalent u w := ⟨refines_trans h.1 g.1, refines_trans g.2 h.2⟩

theorem context {u v : List ℕ} (h : DecEquivalent u v) (p s : List ℕ) :
    DecEquivalent (p ++ u ++ s) (p ++ v ++ s) :=
  ⟨refines_context h.1 p s, refines_context h.2 p s⟩

theorem append_left {u v : List ℕ} (h : DecEquivalent u v) (a : List ℕ) :
    DecEquivalent (a ++ u) (a ++ v) := by simpa using h.context a []

theorem append_right {u v : List ℕ} (h : DecEquivalent u v) (a : List ℕ) :
    DecEquivalent (u ++ a) (v ++ a) := by simpa using h.context [] a

theorem filterLE {u v : List ℕ} (h : DecEquivalent u v) (k : ℕ) :
    DecEquivalent (u.filter (· ≤ k)) (v.filter (· ≤ k)) :=
  ⟨refines_filterLE h.1 k, refines_filterLE h.2 k⟩

theorem filterLT {u v : List ℕ} (h : DecEquivalent u v) (k : ℕ) :
    DecEquivalent (u.filter (· < k)) (v.filter (· < k)) := by
  cases k with
  | zero => simpa using refl []
  | succ k => simpa only [Nat.lt_succ_iff] using h.filterLE k

private theorem has_of_refines {u v : List ℕ} (h : Refines u v) (n : ℕ)
    (hs : HasDecreasing n u) : HasDecreasing n v := by
  obtain ⟨s, hs, hd, hl⟩ := hs
  obtain ⟨t, ht, htd, htl, _, _⟩ := h s hs hd
  exact ⟨t, ht, htd, htl.trans hl⟩

theorem has {u v : List ℕ} (h : DecEquivalent u v) (n : ℕ) :
    HasDecreasing n u ↔ HasDecreasing n v :=
  ⟨has_of_refines h.1 n, has_of_refines h.2 n⟩

end DecEquivalent

theorem left_equivalent {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    DecEquivalent [x,z,y] [z,x,y] :=
  ⟨left_forward hxy hyz, left_backward hxy hyz⟩

theorem right_equivalent {x y z : ℕ} (hxy : x < y) (hyz : y < z) :
    DecEquivalent [y,x,z] [y,z,x] :=
  ⟨right_forward hxy hyz, right_backward hxy hyz⟩

theorem left_move {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (pre post : List ℕ) (n : ℕ) :
    HasDecreasing n (pre ++ [x,z,y] ++ post) ↔ HasDecreasing n (pre ++ [z,x,y] ++ post) :=
  ((left_equivalent hxy hyz).context pre post).has n

theorem right_move {x y z : ℕ} (hxy : x < y) (hyz : y < z)
    (pre post : List ℕ) (n : ℕ) :
    HasDecreasing n (pre ++ [y,x,z] ++ post) ↔ HasDecreasing n (pre ++ [y,z,x] ++ post) :=
  ((right_equivalent hxy hyz).context pre post).has n

private theorem slide_suffix {x y : ℕ} (s : List ℕ) (hxy : x < y)
    (hys : ∀ z ∈ s, y < z) (hs : s.Pairwise (· < ·)) :
    DecEquivalent (y :: (s ++ [x])) (y :: x :: s) := by
  induction s generalizing y with
  | nil => exact DecEquivalent.refl _
  | cons z t ih =>
    have hyz := hys z (by simp)
    obtain ⟨hzt, ht⟩ := List.pairwise_cons.mp hs
    have h₁ := (ih (hxy.trans hyz) hzt ht).append_left [y]
    have h₂ := (right_equivalent hxy hyz).symm.append_right t
    exact h₁.trans h₂

private theorem slide_prefix {x y : ℕ} (p : List ℕ) (hxy : x < y)
    (hpx : ∀ z ∈ p, z < x) (hp : p.Pairwise (· < ·)) :
    DecEquivalent (p ++ [y,x]) (y :: (p ++ [x])) := by
  induction p with
  | nil => exact DecEquivalent.refl _
  | cons a t ih =>
    have hax := hpx a (by simp)
    have htail : ∀ z ∈ t, z < x := fun b hb => hpx b (List.mem_cons_of_mem _ hb)
    obtain ⟨hat, ht⟩ := List.pairwise_cons.mp hp
    have h₁ := (ih htail ht).append_left [a]
    cases t with
    | nil => exact h₁.trans (left_equivalent hax hxy)
    | cons b s =>
      have hab := hat b (by simp)
      have hby := (htail b (by simp)).trans hxy
      have h₂ := (left_equivalent hab hby).append_right (s ++ [x])
      exact h₁.trans h₂

/-- Reading a sorted row followed by its incoming label is equivalent to
reading the outgoing label followed by the new row. Here `p` is the row
prefix below the incoming label `x`, and `y` is the first larger entry. -/
theorem row_replacement {x y : ℕ} (p s : List ℕ) (hxy : x < y)
    (hpx : ∀ z ∈ p, z < x) (hys : ∀ z ∈ s, y < z)
    (hp : p.Pairwise (· < ·)) (hs : s.Pairwise (· < ·)) :
    DecEquivalent ((p ++ y :: s) ++ [x]) (y :: (p ++ x :: s)) := by
  have h₁ := (slide_suffix s hxy hys hs).append_left p
  have h₂ := (slide_prefix p hxy hpx hp).append_right s
  simp only [List.cons_append, List.nil_append, List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂


end MathToolbox.Knuth

namespace MathToolbox.RowInsertion

open MathToolbox.Knuth
open scoped List

private theorem bump_decompose {x y : ℕ} {row new : List ℕ}
    (hx : x ∉ row) (h : bump x row = (new, some y)) :
    ∃ p s, row = p ++ y :: s ∧ new = p ++ x :: s ∧ ∀ a ∈ p, a < x := by
  induction row generalizing new with
  | nil => simp [bump] at h
  | cons a as ih =>
    by_cases hxa : x < a
    · simp only [bump, if_pos hxa, Prod.mk.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], as, rfl, rfl, by simp⟩
    · rcases hb : bump x as with ⟨next, carry⟩
      simp only [bump, if_neg hxa, hb, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨p, s, hr, hs, hp⟩ := ih (fun hm => hx (List.mem_cons_of_mem _ hm)) hb
      have hne : x ≠ a := fun he => hx (by simp [he])
      refine ⟨a :: p, s, by simp [hr], by simp [hs], ?_⟩
      intro b hb'
      rcases List.mem_cons.mp hb' with rfl | hm
      · omega
      · exact hp b hm

/-- The concrete single-row bump preserves the decreasing lengths after
placing any displaced entry before the updated row. -/
theorem bump_reading (x : ℕ) (row : List ℕ) (hs : row.Pairwise (· < ·))
    (hx : x ∉ row) :
    DecEquivalent (row ++ [x]) ((bump x row).2.toList ++ (bump x row).1) := by
  rcases hb : bump x row with ⟨next, carry⟩
  cases carry with
  | none =>
    rw [bump_eq_append hb]
    exact DecEquivalent.refl _
  | some y =>
    obtain ⟨p, s, hr, hn, hp⟩ := bump_decompose hx hb
    have hxy := lt_of_bump_carry (congrArg Prod.snd hb)
    rw [hr] at hs ⊢
    rw [hn]
    obtain ⟨hps, hys, _⟩ := List.pairwise_append.mp hs
    obtain ⟨hy, hss⟩ := List.pairwise_cons.mp hys
    exact row_replacement p s hxy hp hy hps hss

/-- Read the tableau from bottom to top, with each row left to right. -/
def readRows (rows : List (List ℕ)) : List ℕ := rows.reverse.flatten

@[simp] theorem readRows_cons (row : List ℕ) (rest : List (List ℕ)) :
    readRows (row :: rest) = readRows rest ++ row := by
  simp [readRows]

/-- A complete insertion pass preserves all decreasing lengths, treating
an unplaced carry as the first label of the output word. -/
theorem push_reading (incoming : Option ℕ) (rows : List (List ℕ))
    (hs : ∀ r ∈ rows, r.Pairwise (· < ·))
    (hn : (incoming.toList ++ rows.flatten).Nodup) :
    DecEquivalent (readRows rows ++ incoming.toList)
      ((push incoming rows).2.toList ++ readRows (push incoming rows).1) := by
  induction rows generalizing incoming with
  | nil => simpa [push, readRows] using DecEquivalent.refl incoming.toList
  | cons row rest ih =>
    cases incoming with
    | none => simpa [push] using DecEquivalent.refl (readRows (row :: rest))
    | some x =>
      have hrow := hs row (by simp)
      have hrest : ∀ r ∈ rest, r.Pairwise (· < ·) := fun r hr => hs r (by simp [hr])
      change (x :: (row ++ rest.flatten)).Nodup at hn
      obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
      have hxrow : x ∉ row := fun hh => hx (List.mem_append_left _ hh)
      have hnodup : ((bump x row).2.toList ++ rest.flatten).Nodup := by
        cases hc : (bump x row).2 with
        | none => simpa [hc] using (List.nodup_append.mp hn).2.1
        | some y =>
          have hy' : y ∈ (bump x row).1 ++ (bump x row).2.toList := by simp [hc]
          have hy : y ∈ row := by
            rcases List.mem_cons.mp ((bump_perm x row).mem_iff.mpr hy') with he | he
            · have hlt := lt_of_bump_carry hc
              omega
            · exact he
          have hnot : y ∉ rest.flatten := fun hm => (List.nodup_append.mp hn).2.2 y hy y hm rfl
          simpa [hc, List.nodup_cons, hnot] using (List.nodup_append.mp hn).2.1
      have h₁ := (bump_reading x row hrow hxrow).append_left (readRows rest)
      have h₂ := (ih (bump x row).2 hrest hnodup).append_right (bump x row).1
      simp only [List.append_assoc, push, readRows_cons, Option.toList_some] at h₁ h₂ ⊢
      exact h₁.trans h₂

private theorem decreasing_length_in_row {w row : List ℕ} (hw : w <+ row)
    (hr : row.Pairwise (· < ·)) (hd : w.Pairwise (· > ·)) : w.length ≤ 1 := by
  have hi := hr.sublist hw
  cases w with
  | nil => simp
  | cons a t =>
    cases t with
    | nil => simp
    | cons b s =>
      have hab := (List.pairwise_cons.mp hi).1 b (by simp)
      have hba := (List.pairwise_cons.mp hd).1 b (by simp)
      omega

theorem no_decreasing_three_in_two {a b : List ℕ}
    (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) :
    ¬HasDecreasing 3 (a ++ b) := by
  rintro ⟨w, hsub, hd, hl⟩
  obtain ⟨u, v, rfl, hu, hv⟩ := List.sublist_append_iff.mp hsub
  obtain ⟨hdu, hdv, _⟩ := List.pairwise_append.mp hd
  have hu' := decreasing_length_in_row hu ha hdu
  have hv' := decreasing_length_in_row hv hb hdv
  rw [List.length_append] at hl
  omega

private theorem bump_first_le (x : ℕ) (r : List ℕ) :
    ∃ h t, (bump x r).1 = h :: t ∧ h ≤ x := by
  cases r with
  | nil => exact ⟨x, [], rfl, le_rfl⟩
  | cons a as =>
    by_cases hx : x < a
    · exact ⟨x, as, by simp [bump, hx], le_rfl⟩
    · exact ⟨a, (bump x as).1, by simp [bump, hx], Nat.le_of_not_gt hx⟩

/-- On two valid rows, the insert would create a third row exactly when
the current row word followed by the incoming label has a decreasing triple. -/
theorem two_rows_overflow_iff {a b : List ℕ} (x : ℕ)
    (hc : Columns a b) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hn : (x :: (a ++ b)).Nodup) :
    (push (some x) [a,b]).2.isSome ↔ HasDecreasing 3 (b ++ a ++ [x]) := by
  have hs : ∀ r ∈ [a,b], r.Pairwise (· < ·) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  have hn' : ((some x).toList ++ [a,b].flatten).Nodup := by simpa using hn
  have he := (push_reading (some x) [a,b] hs hn').has 3
  have ho := push_strict (some x) [a,b] hs hn'
  have hno (u v : List ℕ) (h : (push (some x) [a,b]) = ([u,v], none)) :
      ¬HasDecreasing 3 (b ++ a ++ [x]) := by
    rw [h] at he ho
    have hf : HasDecreasing 3 (b ++ a ++ [x]) ↔ HasDecreasing 3 (v ++ u) := by
      simpa [readRows] using he
    exact fun hw => no_decreasing_three_in_two (ho v (by simp)) (ho u (by simp)) (hf.mp hw)
  cases hfirst : (bump x a).2 with
  | none =>
    have hp : push (some x) [a,b] = ([(bump x a).1,b], none) := by simp [push, hfirst]
    simpa [hp] using hno _ _ hp
  | some y =>
    cases hlast : (bump y b).2 with
    | none =>
      have hp : push (some x) [a,b] = ([(bump x a).1,(bump y b).1], none) := by
        simp [push, hfirst, hlast]
      simpa [hp] using hno _ _ hp
    | some z =>
      have hp : push (some x) [a,b] = ([(bump x a).1,(bump y b).1], some z) := by
        simp [push, hfirst, hlast]
      rw [hp] at he
      simp only [hp, Option.isSome_some, true_iff]
      have hf : HasDecreasing 3 (b ++ a ++ [x]) ↔
          HasDecreasing 3 (z :: ((bump y b).1 ++ (bump x a).1)) := by
        simpa [readRows] using he
      apply hf.mpr
      obtain ⟨v, vt, hv, hle⟩ := bump_first_le y b
      obtain ⟨u, ut, hu, _⟩ := bump_first_le x a
      have hcol := columns_bump_pair hc hfirst
      rw [hv, hu] at hcol
      have huv : u < v := by cases hcol; assumption
      have hzv := hle.trans_lt (lt_of_bump_carry hlast)
      refine ⟨[z,v,u], ?_, by simp [List.pairwise_cons, hzv, huv, huv.trans hzv], rfl⟩
      rw [hv, hu]
      apply List.Sublist.cons_cons
      apply List.Sublist.cons_cons
      exact List.sublist_append_of_sublist_right ((List.nil_sublist ut).cons_cons u)

/-- Truncating each row gives exactly the truncated bottom-to-top word. -/
theorem readRows_restrict (k : ℕ) (rows : List (List ℕ)) :
    readRows (rows.map (restrict k)) = (readRows rows).filter (· ≤ k) := by
  induction rows with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons, readRows_cons, List.filter_append, ih, restrict]

/-- The word invariant survives the deletion of labels above a cut.
In particular, a scan may delete its unique current maximum this way. -/
theorem cut_restrict {word : List ℕ} {rows : List (List ℕ)}
    (h : DecEquivalent word (readRows rows)) (k : ℕ) :
    DecEquivalent (word.filter (· ≤ k)) (readRows (rows.map (restrict k))) := by
  rw [readRows_restrict]
  exact h.filterLE k

/-- For the other scan step, a successful insertion advances the cut word
by appending the left endpoint of the newly active chord. -/
theorem cut_insert {word : List ℕ} {rows out : List (List ℕ)} {x i : ℕ}
    (h : DecEquivalent word (readRows rows))
    (hs : ∀ r ∈ rows, r.Pairwise (· < ·)) (hn : (x :: rows.flatten).Nodup)
    (hi : pushWithIndex x rows = some (out, i)) :
    DecEquivalent (word ++ [x]) (readRows out) := by
  have hp := push_reading (some x) rows hs (by simpa using hn)
  rw [push_of_pushWithIndex hi] at hp
  exact (h.append_right [x]).trans (by simpa using hp)

/-- A decreasing triple at a cut can be detected directly on the active
word, without exposing its tableau representation. -/
theorem cut_overflow_iff {word a b : List ℕ} (x : ℕ)
    (hw : DecEquivalent word (readRows [a,b]))
    (hc : Columns a b) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (hn : (x :: (a ++ b)).Nodup) :
    (push (some x) [a,b]).2.isSome ↔ HasDecreasing 3 (word ++ [x]) := by
  have h := (hw.append_right [x]).has 3
  rw [two_rows_overflow_iff x hc ha hb hn]
  simpa [readRows] using h.symm

/-- The operational part of a right-to-left endpoint scan. An opening step
appends a fresh active label via row insertion; a closing step drops labels
above the new cut. The constructors do not assume the word invariant. -/
inductive CutTrace : List ℕ → List (List ℕ) → Prop
  | empty : CutTrace [] [[],[]]
  | insert {word rows out x i} : CutTrace word rows →
      (∀ r ∈ rows, r.Pairwise (· < ·)) → (x :: rows.flatten).Nodup →
      pushWithIndex x rows = some (out, i) → CutTrace (word ++ [x]) out
  | restrict {word rows} (k : ℕ) : CutTrace word rows →
      CutTrace (word.filter (· < k)) (rows.map (fun r => r.filter (· < k)))

theorem cut_restrictLT {word : List ℕ} {rows : List (List ℕ)}
    (h : DecEquivalent word (readRows rows)) (k : ℕ) :
    DecEquivalent (word.filter (· < k)) (readRows (rows.map (fun r => r.filter (· < k)))) := by
  have hf : ∀ rs : List (List ℕ),
      readRows (rs.map (fun r => r.filter (· < k))) = (readRows rs).filter (· < k) := by
    intro rs
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.map_cons, readRows_cons, List.filter_append, ih]
  rw [hf]
  exact h.filterLT k

/-- Any number or interleaving of insertions and deletions preserves the
decreasing-subsequence invariant of the cut word. -/
theorem CutTrace.reading {word : List ℕ} {rows : List (List ℕ)}
    (h : CutTrace word rows) : DecEquivalent word (readRows rows) := by
  induction h with
  | empty => exact DecEquivalent.refl []
  | insert _ hs hn hi ih => exact cut_insert ih hs hn hi
  | restrict k _ ih => exact cut_restrictLT ih k

/-- The tableau contains exactly the active labels, with their original
multiplicities, at every cut of the trace. -/
theorem CutTrace.labels {word : List ℕ} {rows : List (List ℕ)}
    (h : CutTrace word rows) : List.Perm word rows.flatten := by
  induction h with
  | empty => exact List.Perm.refl []
  | @insert word rows out x i _ _ _ hi ih =>
    have hp := push_perm (some x) rows
    rw [push_of_pushWithIndex hi] at hp
    have hperm : List.Perm (x :: rows.flatten) out.flatten := by simpa using hp
    exact (List.perm_append_singleton x word).trans ((ih.cons x).trans hperm)
  | restrict k _ ih =>
    rw [← List.filter_flatten]
    exact ih.filter (· < k)

theorem row_max_filter {row : List ℕ} {k : ℕ} (hs : row.Pairwise (· < ·))
    (hk : k ∈ row) (hb : ∀ x ∈ row, x ≤ k) :
    row.getLast? = some k ∧ row.filter (· < k) = row.dropLast := by
  have hn : row ≠ [] := List.ne_nil_of_mem hk
  let y := row.getLast hn
  have hy : y ≤ k := hb y (List.getLast_mem hn)
  have he : row.dropLast ++ [y] = row := List.dropLast_append_getLast hn
  have hi (a : ℕ) (ha : a ∈ row.dropLast) : a < y := hs.rel_dropLast_getLast ha
  have hky : k = y := by
    rw [← he] at hk
    rcases List.mem_append.mp hk with hh | hh
    · have := hi k hh
      omega
    · simpa using hh
  constructor
  · simpa only [List.getLast?_eq_some_getLast hn] using congrArg some hky.symm
  · have hf : row.dropLast.filter (· < k) = row.dropLast :=
      List.filter_eq_self.mpr fun a ha => decide_eq_true (by simpa [hky] using hi a ha)
    nth_rw 1 [← he]
    rw [List.filter_append, hf]
    simp [hky]

private theorem max_last_above {upper lower : List ℕ} {k : ℕ}
    (hc : Columns upper lower) (hk : upper.getLast? = some k) (hb : ∀ x ∈ lower, x ≤ k) :
    lower.length ≤ upper.dropLast.length := by
  induction hc with
  | nil => simp
  | @cons a b upper lower hab hc ih =>
    cases upper with
    | nil =>
      have hak : a = k := by simpa using hk
      have hbk := hb b (by simp)
      omega
    | cons c t =>
      have hk' : (c :: t).getLast? = some k := by simpa using hk
      have hlen := ih hk' (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      simpa using Nat.succ_le_succ hlen

/-- Filtering off the present maximum of a valid tableau removes exactly
one cell at a legal corner. The statement identifies the affected row,
including the case of removing its only cell. -/
theorem max_filter_corner (rows : List (List ℕ)) (k : ℕ)
    (hc : ColumnOrdered rows) (hs : ∀ r ∈ rows, r.Pairwise (· < ·))
    (hn : rows.flatten.Nodup) (hk : k ∈ rows.flatten)
    (hb : ∀ x ∈ rows.flatten, x ≤ k) :
    ∃ i, CornerAt i rows ∧ rows.map List.length =
      growRow i ((rows.map (fun r => r.filter (· < k))).map List.length) := by
  induction rows with
  | nil => simp at hk
  | cons row tail ih =>
    change k ∈ row ++ tail.flatten at hk
    change (row ++ tail.flatten).Nodup at hn
    have hnd := List.nodup_append.mp hn
    have hhead : ∀ x ∈ row, x ≤ k := fun x hx => hb x (List.mem_append_left _ hx)
    have htail : ∀ x ∈ tail.flatten, x ≤ k := fun x hx => hb x (List.mem_append_right _ hx)
    by_cases hm : k ∈ row
    · obtain ⟨hl, hf⟩ := row_max_filter (hs row (by simp)) hm hhead
      have hne := List.ne_nil_of_mem hm
      have hlen : row.length = row.dropLast.length + 1 := by
        have hh := List.length_pos_iff.mpr hne
        rw [List.length_dropLast]
        omega
      refine ⟨0, ⟨hne, ?_⟩, ?_⟩
      · cases tail with
        | nil => simp
        | cons b bs =>
          intro s hm'
          have he : b = s := by simpa using hm'
          subst s
          exact max_last_above hc.1 hl (fun x hx => htail x (List.mem_append_left _ hx))
      · have hn' : k ∉ tail.flatten := fun ht => hnd.2.2 k hm k ht rfl
        have ht : tail.map (fun r => r.filter (· < k)) = tail := by
          calc
            tail.map (fun r => r.filter (· < k)) = tail.map id := by
              apply List.map_congr_left
              intro r hr
              apply List.filter_eq_self.mpr
              intro x hx
              have he : x ∈ tail.flatten := List.mem_flatten.mpr ⟨r, hr, hx⟩
              have hle := htail x he
              exact decide_eq_true (lt_of_le_of_ne hle (fun eq => hn' (eq ▸ he)))
            _ = tail := by simp
        simp only [List.map_cons, growRow, hf, ht]
        rw [hlen]
    · have ht := (List.mem_append.mp hk).resolve_left hm
      have hf : row.filter (· < k) = row := List.filter_eq_self.mpr fun x hx =>
        decide_eq_true (lt_of_le_of_ne (hhead x hx) (fun eq => hm (eq ▸ hx)))
      have hct : ColumnOrdered tail := by cases tail <;> first | exact True.intro | exact hc.2
      obtain ⟨i, hi, hshape⟩ := ih hct (fun r hr => hs r (by simp [hr])) hnd.2.1 ht htail
      refine ⟨i + 1, hi, ?_⟩
      simp only [List.map_cons, growRow, hf]
      exact congrArg (List.cons row.length) hshape


end MathToolbox.RowInsertion


namespace OMA.S_oeis_a194091


open PowerSeries
open scoped BigOperators

/-- The generating function clause implies a recursion for the squaregraph counts. -/
theorem squaregraphs_coeff_recurrence (he : A.subst (X * T ^ 2) = T - 1) (n : ℕ) :
    (squaregraphs n : ℤ) =
      coeff n (T - 1) -
        (∑ k ∈ Finset.range n, (squaregraphs k : ℤ) * coeff (n - k) ((T ^ 2) ^ k)) := by
  have ht : constantCoeff T = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    norm_num [T, catalan_zero, catalan_one, catalan_two]
  have ht₂ : constantCoeff (T ^ 2) = 1 := by simp [ht]
  simpa only [A, coeff_mk] using MathToolbox.coeff_eq_sub_of_subst_X_mul A (T ^ 2) (T - 1)
    ht₂ n he


end OMA.S_oeis_a194091

namespace OMA.S_oeis_a194091

private theorem endpoints_of_equal_gaps {n : ℕ} {m : Matching n}
    {j k : Fin (2 * n)} (_hjk : j < k)
    (h : ∀ i : Chord m, onArc i j ↔ onArc i k) (i : Chord m) :
    (j ≤ i.val ∧ i.val < k) ↔ (j ≤ m.val i.val ∧ m.val i.val < k) := by
  have hi := i.property
  have hh := h i
  unfold onArc at hh
  omega

private theorem same_interval_side_of_crossing {n : ℕ} {m : Matching n}
    {j k : Fin (2 * n)} (hjk : j < k)
    (h : ∀ i : Chord m, onArc i j ↔ onArc i k)
    {a b : Chord m} (hab : (crossingGraph m).Adj a b) :
    (j ≤ a.val ∧ a.val < k) ↔ (j ≤ b.val ∧ b.val < k) := by
  have ha := endpoints_of_equal_gaps hjk h a
  have hb := endpoints_of_equal_gaps hjk h b
  change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at hab
  rcases hab with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ <;> omega

private theorem constant_on_walk {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (h : ∀ ⦃a b⦄, G.Adj a b → (P a ↔ P b))
    {a b : V} (w : G.Walk a b) : P a ↔ P b := by
  induction w with
  | nil => rfl
  | cons hab _ ih => exact (h hab).trans ih

/-- A connected crossing graph has distinct boundary-gap regions. -/
theorem connected_distinctGapRegions {n : ℕ} (m : Matching n)
    (hc : (crossingGraph m).Connected) : distinctGapRegions m := by
  have impossible {j k : Fin (2 * n)} (hjk : j < k)
      (h : (fun i : Chord m => onArc i j) = (fun i : Chord m => onArc i k)) : False := by
    have hgap (i : Chord m) : onArc i j ↔ onArc i k := Iff.of_eq (congrFun h i)
    let P (v : Fin (2 * n)) : Prop := j ≤ v ∧ v < k
    have chord_at (v : Fin (2 * n)) : ∃ i : Chord m, P i.val ↔ P v := by
      by_cases hv : v < m.val v
      · exact ⟨⟨v, hv⟩, Iff.rfl⟩
      · have hv' : m.val v < v := lt_of_le_of_ne (le_of_not_gt hv) (m.property.2 v)
        let i : Chord m := ⟨m.val v, by simpa only [m.property.1 v] using hv'⟩
        refine ⟨i, ?_⟩
        have hh := endpoints_of_equal_gaps hjk hgap i
        simpa only [P, i, m.property.1 v] using hh
    obtain ⟨a, ha⟩ := chord_at j
    obtain ⟨b, hb⟩ := chord_at k
    obtain ⟨w⟩ := hc.preconnected a b
    have hab := constant_on_walk (fun i : Chord m => P i.val)
      (fun {x y} h => same_interval_side_of_crossing (a := x) (b := y) hjk hgap h) w
    exact (lt_irrefl k) ((hb.mp (hab.mp (ha.mpr ⟨le_rfl, hjk⟩))).2)
  intro j k h
  rcases lt_trichotomy j k with hjk | h | hkj
  · exact (impossible hjk h).elim
  · exact h
  · exact (impossible hkj h.symm).elim

private theorem chord_representative {n : ℕ} (m : Matching n) (v : Fin (2 * n)) :
    ∃ a : Chord m, v = a.val ∨ v = m.val a.val := by
  by_cases hv : v < m.val v
  · exact ⟨⟨v, hv⟩, Or.inl rfl⟩
  · have hv' : m.val v < v := lt_of_le_of_ne (le_of_not_gt hv) (m.property.2 v)
    exact ⟨⟨m.val v, by simpa only [m.property.1 v] using hv'⟩,
      Or.inr (m.property.1 v).symm⟩

private theorem disjoint_endpoints {n : ℕ} {m : Matching n} {a b : Chord m}
    (h : a ≠ b) :
    a.val ≠ b.val ∧ a.val ≠ m.val b.val ∧
      m.val a.val ≠ b.val ∧ m.val a.val ≠ m.val b.val := by
  have ha := a.property
  have hb := b.property
  refine ⟨fun he => h (Subtype.ext he), ?_, ?_, ?_⟩
  · intro he
    have he' : m.val a.val = b.val := by rw [he, m.property.1]
    omega
  · intro he
    have he' : a.val = m.val b.val := by rw [← he, m.property.1]
    omega
  · exact fun he => h (Subtype.ext (m.property.1.injective he))

private def inOpenChord {n : ℕ} {m : Matching n} (d : Chord m) (v : Fin (2 * n)) : Prop :=
  d.val < v ∧ v < m.val d.val

private theorem outside_chord_no_split {n : ℕ} {m : Matching n} {c d : Chord m}
    (hd : ¬ (crossingGraph m).Reachable c d) {a : Chord m}
    (ha : (crossingGraph m).Reachable c a) :
    inOpenChord d a.val ↔ inOpenChord d (m.val a.val) := by
  have hne : a ≠ d := fun he => hd (he ▸ ha)
  obtain ⟨h₁, h₂, h₃, h₄⟩ := disjoint_endpoints hne
  have hadj : ¬ (crossingGraph m).Adj a d := fun h => hd (ha.trans h.reachable)
  change ¬ ((_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _)) at hadj
  have hap := a.property
  have hdp := d.property
  unfold inOpenChord
  omega

/-- A chord outside a crossing component cannot separate any two of its endpoints. -/
theorem component_same_side {n : ℕ} {m : Matching n} {c d : Chord m}
    (hd : ¬ (crossingGraph m).Reachable c d) {a b : Chord m}
    (ha : (crossingGraph m).Reachable c a) (hb : (crossingGraph m).Reachable c b) :
    inOpenChord d a.val ↔ inOpenChord d b.val := by
  have hw (a b : Chord m) (ha : (crossingGraph m).Reachable c a)
      (w : (crossingGraph m).Walk a b) :
      inOpenChord d a.val ↔ inOpenChord d b.val := by
    induction w with
    | nil => rfl
    | @cons a x b hax w ih =>
      have hx := ha.trans hax.reachable
      have h₁ := outside_chord_no_split hd ha
      have h₂ := outside_chord_no_split hd hx
      have hstep : inOpenChord d a.val ↔ inOpenChord d x.val := by
        change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at hax
        unfold inOpenChord at *
        rcases hax with ⟨h₃,h₄,h₅⟩ | ⟨h₃,h₄,h₅⟩ <;> omega
      exact hstep.trans (ih hx)
  obtain ⟨w⟩ := ha.symm.trans hb
  exact hw a b ha w

/-- An outside chord fits in one cyclic gap of the component. Either no
component endpoint lies between its two endpoints, or all component endpoints
do, in which case the gap crosses the cut in the linear order. -/
theorem outside_endpoints_same_cyclic_gap {n : ℕ} {m : Matching n} {c d : Chord m}
    (hd : ¬ (crossingGraph m).Reachable c d) :
    (∀ a : Chord m, (crossingGraph m).Reachable c a →
      (a.val < d.val ↔ a.val < m.val d.val) ∧
      (m.val a.val < d.val ↔ m.val a.val < m.val d.val)) ∨
    (∀ a : Chord m, (crossingGraph m).Reachable c a →
      inOpenChord d a.val ∧ inOpenChord d (m.val a.val)) := by
  have hc : (crossingGraph m).Reachable c c := ⟨.nil⟩
  by_cases h : inOpenChord d c.val
  · right
    intro a ha
    have ha' := (component_same_side hd hc ha).mp h
    exact ⟨ha', (outside_chord_no_split hd ha).mp ha'⟩
  · left
    intro a ha
    have ha' : ¬ inOpenChord d a.val := fun hv => h ((component_same_side hd hc ha).mpr hv)
    have hb' : ¬ inOpenChord d (m.val a.val) :=
      fun hv => ha' ((outside_chord_no_split hd ha).mpr hv)
    have hne : a ≠ d := fun he => hd (he ▸ ha)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := disjoint_endpoints hne
    have same {v : Fin (2 * n)} (hne : v ≠ d.val) (hnot : ¬ inOpenChord d v) :
        v < d.val ↔ v < m.val d.val := by
      refine ⟨fun hv => hv.trans d.property, fun hv => ?_⟩
      by_contra hlt
      exact hnot ⟨lt_of_le_of_ne (le_of_not_gt hlt) hne.symm, hv⟩
    exact ⟨same h₁ ha', same h₃ hb'⟩

/-- Endpoints of chords reachable from the root chord. -/
def componentEndpoint {n : ℕ} {m : Matching n} (root : Chord m) (v : Fin (2 * n)) : Prop :=
  ∃ a : Chord m, (crossingGraph m).Reachable root a ∧ (v = a.val ∨ v = m.val a.val)

theorem componentEndpoint_partner_iff {n : ℕ} {m : Matching n} (root : Chord m)
    (v : Fin (2 * n)) : componentEndpoint root (m.val v) ↔ componentEndpoint root v := by
  have forward (x : Fin (2 * n)) : componentEndpoint root x → componentEndpoint root (m.val x) := by
    rintro ⟨a, ha, rfl | rfl⟩
    · exact ⟨a, ha, Or.inr rfl⟩
    · exact ⟨a, ha, Or.inl (m.property.1 a.val)⟩
  exact ⟨fun h => m.property.1 v ▸ forward (m.val v) h, forward v⟩

/-- An endpoint is in the indexed gap when it is outside the root component and
the component endpoints preceding it have the specified signature. -/
def componentGap {n : ℕ} {m : Matching n} (root : Chord m)
    (signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop)
    (v : Fin (2 * n)) : Prop :=
  ¬ componentEndpoint root v ∧ ∀ w, (w.val < v ↔ signature w)

/-- Once the root component contains the first endpoint, the partner of an
endpoint in a gap is in the same gap, including the gap after the last root endpoint. -/
theorem componentGap_partner {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0)
    {signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop}
    {v : Fin (2 * n)} (hv : componentGap root signature v) :
    componentGap root signature (m.val v) := by
  refine ⟨fun h => hv.1 ((componentEndpoint_partner_iff root v).mp h), ?_⟩
  obtain ⟨d, hdv⟩ := chord_representative m v
  have hd : ¬ (crossingGraph m).Reachable root d := fun h => hv.1 ⟨d, h, hdv⟩
  rcases outside_endpoints_same_cyclic_gap hd with hgap | hwrap
  · intro w
    obtain ⟨a, ha, hw⟩ := w.property
    have hs : w.val < d.val ↔ w.val < m.val d.val := by
      rcases hw with hw | hw
      · simpa only [hw] using (hgap a ha).1
      · simpa only [hw] using (hgap a ha).2
    rcases hdv with rfl | rfl
    · exact hs.symm.trans (hv.2 w)
    · rw [m.property.1 d.val]
      exact hs.trans (hv.2 w)
  · have h := (hwrap root ⟨.nil⟩).1.1
    change d.val.val < root.val.val at h
    omega

/-- The matching restricts to a fixed-point-free involution on each gap. -/
theorem componentGap_has_matching {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0)
    (signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop) :
    ∃ f : {v // componentGap root signature v} → {v // componentGap root signature v},
      Function.Involutive f ∧ ∀ v, f v ≠ v := by
  refine ⟨fun v => ⟨m.val v.val, componentGap_partner hroot v.property⟩, ?_, ?_⟩
  · intro v
    exact Subtype.ext (m.property.1 v.val)
  · intro v h
    exact m.property.2 v.val (congrArg Subtype.val h)

/-- A fixed-point-free involution of a finite linear order partitions it into pairs. -/
theorem even_card_of_matching {V : Type*} [LinearOrder V] [Fintype V]
    (f : V → V) (hf : Function.Involutive f) (hne : ∀ v, f v ≠ v) :
    Even (Fintype.card V) := by
  classical
  let e : {v : V // v < f v} × Bool ≃ V :=
    { toFun := fun (v, b) => if b then f v.val else v.val
      invFun := fun v =>
        if h : v < f v then (⟨v, h⟩, false)
        else (⟨f v, by rw [hf]; exact lt_of_le_of_ne (le_of_not_gt h) (hne v)⟩, true)
      left_inv := by
        rintro ⟨⟨v, hv⟩, b⟩
        cases b
        · simp [hv]
        · have h : ¬ f v < v := not_lt_of_ge hv.le
          simp [h, hf v]
      right_inv := by
        intro v
        by_cases h : v < f v <;> simp [h, hf v] }
  rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_bool]
  exact ⟨Fintype.card {v : V // v < f v}, Nat.mul_two _⟩

theorem componentGap_even_card {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0)
    (signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop)
    [Fintype {v // componentGap root signature v}] :
    Even (Fintype.card {v // componentGap root signature v}) := by
  obtain ⟨f, hf, hne⟩ := componentGap_has_matching hroot signature
  exact even_card_of_matching f hf hne

/-- Transport the restriction of a matching along an increasing enumeration
whose range is closed under the partner map. -/
noncomputable def relabelMatching {n k : ℕ} (m : Matching n)
    (e : Fin (2 * k) ↪o Fin (2 * n))
    (closed : ∀ i, ∃ j, e j = m.val (e i)) : Matching k := by
  classical
  let f := fun i => Classical.choose (closed i)
  have hf (i) : e (f i) = m.val (e i) := Classical.choose_spec (closed i)
  exact ⟨f, fun i => e.injective (by rw [hf, hf, m.property.1]),
    fun i h => m.property.2 (e i) ((hf i).symm.trans (congrArg e h))⟩

theorem relabelMatching_partner {n k : ℕ} (m : Matching n)
    (e : Fin (2 * k) ↪o Fin (2 * n))
    (closed : ∀ i, ∃ j, e j = m.val (e i)) (i : Fin (2 * k)) :
    e ((relabelMatching m e closed).val i) = m.val (e i) :=
  Classical.choose_spec (closed i)

/-- Increasing relabeling preserves and reflects crossing on the chosen chords. -/
noncomputable def relabelMatching_crossingEmbedding {n k : ℕ} (m : Matching n)
    (e : Fin (2 * k) ↪o Fin (2 * n))
    (closed : ∀ i, ∃ j, e j = m.val (e i)) :
    crossingGraph (relabelMatching m e closed) ↪g crossingGraph m where
  toFun i := ⟨e i.val, by rw [← relabelMatching_partner m e closed]; exact e.strictMono i.property⟩
  inj' x y h := Subtype.ext (e.injective (congrArg Subtype.val h))
  map_rel_iff' {a b} := by
    change (e a.val < e b.val ∧ e b.val < m.val (e a.val) ∧
        m.val (e a.val) < m.val (e b.val)) ∨
      (e b.val < e a.val ∧ e a.val < m.val (e b.val) ∧
        m.val (e b.val) < m.val (e a.val)) ↔
      (a.val < b.val ∧ b.val < (relabelMatching m e closed).val a.val ∧
        (relabelMatching m e closed).val a.val < (relabelMatching m e closed).val b.val) ∨
      (b.val < a.val ∧ a.val < (relabelMatching m e closed).val b.val ∧
        (relabelMatching m e closed).val b.val < (relabelMatching m e closed).val a.val)
    have commutes := relabelMatching_partner m e closed
    rw [← commutes a.val, ← commutes b.val]
    simp only [e.lt_iff_lt]

/-- Every gap can be enumerated in increasing order and its matching moved to
the standard labels. The enumeration has exactly the given gap as its range. -/
theorem componentGap_standardMatching {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0)
    (signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop) :
    ∃ (k : ℕ) (e : Fin (2 * k) ↪o Fin (2 * n)) (q : Matching k),
      (∀ v, (∃ i, e i = v) ↔ componentGap root signature v) ∧
      (∀ i, e (q.val i) = m.val (e i)) ∧
      Nonempty (crossingGraph q ↪g crossingGraph m) := by
  classical
  let V := {v // componentGap root signature v}
  let : Fintype V := Fintype.ofFinite V
  obtain ⟨k, hk⟩ := componentGap_even_card hroot signature
  let iso : Fin (2 * k) ≃o V := monoEquivOfFin V (hk.trans (Nat.two_mul k).symm)
  let e : Fin (2 * k) ↪o Fin (2 * n) :=
    iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hr (v) : (∃ i, e i = v) ↔ componentGap root signature v := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (iso i).property
    · intro hv
      exact ⟨iso.symm ⟨v, hv⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨v, hv⟩)⟩
  have hc (i) : ∃ j, e j = m.val (e i) :=
    (hr _).mpr (componentGap_partner hroot (iso i).property)
  exact ⟨k, e, relabelMatching m e hc, hr, relabelMatching_partner m e hc,
    ⟨relabelMatching_crossingEmbedding m e hc⟩⟩

/-- Standardizing the labels of a gap preserves the prohibition on crossing triples. -/
theorem componentGap_standardMatching_cliqueFree {n : ℕ} {m : Matching n}
    {root : Chord m} (hroot : root.val.val = 0)
    (signature : {w : Fin (2 * n) // componentEndpoint root w} → Prop)
    (hm : (crossingGraph m).CliqueFree 3) :
    ∃ (k : ℕ) (e : Fin (2 * k) ↪o Fin (2 * n)) (q : Matching k),
      (∀ v, (∃ i, e i = v) ↔ componentGap root signature v) ∧
      (∀ i, e (q.val i) = m.val (e i)) ∧ (crossingGraph q).CliqueFree 3 := by
  obtain ⟨k, e, q, hr, hp, ⟨embedding⟩⟩ := componentGap_standardMatching hroot signature
  refine ⟨k, e, q, hr, hp, ?_⟩
  by_contra hq
  have htop := (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp hq
  exact (htop.trans embedding.isContained).not_cliqueFree hm

/-- Count the elements of a finite ordered set strictly before a cut. -/
def cutRank {V : Type*} [LinearOrder V] (s : Finset V) (v : V) : ℕ :=
  (s.filter (· < v)).card

/-- A rank identifies the entire initial segment, even if several cuts have that rank. -/
theorem cutRank_eq_iff {V : Type*} [LinearOrder V] (s : Finset V) (v w : V) :
    cutRank s v = cutRank s w ↔ ∀ x ∈ s, (x < v ↔ x < w) := by
  have ordered (a b : V) (hab : a ≤ b)
      (h : cutRank s a = cutRank s b) : s.filter (· < a) = s.filter (· < b) := by
    apply Finset.eq_of_subset_of_card_le ?_ h.ge
    intro x hx
    obtain ⟨hs, ha⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hs, ha.trans_le hab⟩
  constructor
  · intro h x hx
    have hs := (le_total v w).elim (fun hv => ordered v w hv h)
      (fun hw => (ordered w v hw h.symm).symm)
    have hm := Finset.ext_iff.mp hs x
    simpa only [Finset.mem_filter, hx, true_and] using hm
  · intro h
    unfold cutRank
    congr 1
    ext x
    by_cases hx : x ∈ s
    · simpa only [Finset.mem_filter, hx, true_and] using h x hx
    · simp [hx]

/-- The finite set of endpoints of the root component. -/
noncomputable def componentEndpoints {n : ℕ} {m : Matching n} (root : Chord m) :
    Finset (Fin (2 * n)) := by
  classical
  exact Finset.univ.filter (componentEndpoint root)

@[simp] theorem mem_componentEndpoints {n : ℕ} {m : Matching n} (root : Chord m)
    (v : Fin (2 * n)) : v ∈ componentEndpoints root ↔ componentEndpoint root v := by
  classical
  simp [componentEndpoints]

/-- Index the gaps by the root endpoint immediately preceding them, starting at
zero. The index type includes gaps with no outside endpoints. -/
noncomputable def gapIndex {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) (v : {v // ¬ componentEndpoint root v}) :
    Fin (componentEndpoints root).card := by
  let s := componentEndpoints root
  have hpos : 0 < cutRank s v.val := by
    have hmem : root.val ∈ s := (mem_componentEndpoints root _).mpr ⟨root, ⟨.nil⟩, Or.inl rfl⟩
    have hne : root.val ≠ v.val := fun h => v.property ((mem_componentEndpoints root _).mp (h ▸ hmem))
    have hlt : root.val < v.val := by
      apply lt_of_le_of_ne _ hne
      change root.val.val ≤ v.val.val
      omega
    exact Finset.card_pos.mpr ⟨root.val, Finset.mem_filter.mpr ⟨hmem, hlt⟩⟩
  have hle : cutRank s v.val ≤ s.card := Finset.card_filter_le _ _
  exact ⟨cutRank s v.val - 1, by change cutRank s v.val - 1 < s.card; omega⟩

theorem gapIndex_eq_iff {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) (v w : {v // ¬ componentEndpoint root v}) :
    gapIndex hroot v = gapIndex hroot w ↔
      ∀ x : {x // componentEndpoint root x}, (x.val < v.val ↔ x.val < w.val) := by
  let s := componentEndpoints root
  have positive (u : {v // ¬ componentEndpoint root v}) : 0 < cutRank s u.val := by
    have hmem : componentEndpoint root root.val := ⟨root, ⟨.nil⟩, Or.inl rfl⟩
    have hne : root.val ≠ u.val := fun h => u.property (h ▸ hmem)
    have hlt : root.val < u.val := by
      apply lt_of_le_of_ne _ hne
      change root.val.val ≤ u.val.val
      omega
    exact Finset.card_pos.mpr ⟨root.val,
      Finset.mem_filter.mpr ⟨(mem_componentEndpoints root _).mpr hmem, hlt⟩⟩
  constructor
  · intro h x
    have he := congrArg Fin.val h
    change cutRank s v.val - 1 = cutRank s w.val - 1 at he
    have hr : cutRank s v.val = cutRank s w.val := by
      have hv := positive v
      have hw := positive w
      omega
    exact (cutRank_eq_iff s _ _).mp hr x.val ((mem_componentEndpoints root _).mpr x.property)
  · intro h
    have hr : cutRank s v.val = cutRank s w.val :=
      (cutRank_eq_iff s _ _).mpr fun x hx => h ⟨x, (mem_componentEndpoints root _).mp hx⟩
    apply Fin.ext
    change cutRank s v.val - 1 = cutRank s w.val - 1
    rw [hr]

theorem gapIndex_partner {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) (v : {v // ¬ componentEndpoint root v}) :
    gapIndex hroot ⟨m.val v.val, fun h =>
      v.property ((componentEndpoint_partner_iff root v.val).mp h)⟩ = gapIndex hroot v := by
  have hv : componentGap root (fun w => w.val < v.val) v.val := ⟨v.property, fun _ => Iff.rfl⟩
  exact (gapIndex_eq_iff hroot _ _).mpr (componentGap_partner hroot hv).2

/-- The outside endpoints split into the fibers of the canonical gap index. -/
noncomputable def gapPartition {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) :
    {v // ¬ componentEndpoint root v} ≃
      Σ i : Fin (componentEndpoints root).card, {v // gapIndex hroot v = i} where
  toFun v := ⟨gapIndex hroot v, ⟨v, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨i, v, rfl⟩
    rfl

theorem cutRank_mono {V : Type*} [LinearOrder V] (s : Finset V) : Monotone (cutRank s) := by
  intro a b hab
  apply Finset.card_le_card
  intro x hx
  obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hm, hl.trans_le hab⟩

/-- An increasing enumeration of a finite set numbers its points by cut rank. -/
theorem cutRank_of_enumeration {V : Type*} [LinearOrder V] {k : ℕ} (s : Finset V)
    (e : Fin k ↪o V) (hr : ∀ v, (∃ i, e i = v) ↔ v ∈ s) (i : Fin k) :
    cutRank s (e i) = i.val := by
  have hs : s.filter (· < e i) = (Finset.Iio i).image e := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hv, hlt⟩
      obtain ⟨j, rfl⟩ := (hr v).mpr hv
      exact ⟨j, e.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨(hr _).mp ⟨j, rfl⟩, e.strictMono hj⟩
  rw [cutRank, hs, Finset.card_image_of_injective _ e.injective, Fin.card_Iio]

/-- For a root endpoint, comparing it with a cut is equivalent to comparing
its rank with the cut rank. -/
theorem lt_cut_iff_rank_lt {V : Type*} [LinearOrder V] {s : Finset V}
    {a v : V} (ha : a ∈ s) : a < v ↔ cutRank s a < cutRank s v := by
  constructor
  · intro hav
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨hm, hl⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hm, hl.trans hav⟩
    · intro h
      have hmem : a ∈ s.filter (· < v) := Finset.mem_filter.mpr ⟨ha, hav⟩
      rw [← h] at hmem
      exact (lt_irrefl a) (Finset.mem_filter.mp hmem).2
  · intro h
    exact lt_of_not_ge fun hv => (not_lt_of_ge (cutRank_mono s hv)) h

/-- All points in a lower-numbered gap precede those in a higher-numbered gap. -/
theorem gapIndex_lt_implies_lt {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) {v w : {v // ¬ componentEndpoint root v}}
    (h : gapIndex hroot v < gapIndex hroot w) : v.val < w.val := by
  change cutRank (componentEndpoints root) v.val - 1 <
    cutRank (componentEndpoints root) w.val - 1 at h
  exact lt_of_not_ge fun hw => (Nat.not_lt_of_ge (Nat.sub_le_sub_right
    (cutRank_mono (componentEndpoints root) hw) 1)) h

/-- The endpoint of rank `j` precedes every point in gap `i` exactly when
`j ≤ i`. This determines the interleaving of the root and gap blocks. -/
theorem componentEndpoint_lt_gap_iff {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) {a : Fin (2 * n)} (ha : componentEndpoint root a)
    (v : {v // ¬ componentEndpoint root v}) :
    a < v.val ↔ cutRank (componentEndpoints root) a ≤ (gapIndex hroot v).val := by
  let s := componentEndpoints root
  have hm : root.val ∈ s := (mem_componentEndpoints root _).mpr ⟨root, ⟨.nil⟩, Or.inl rfl⟩
  have hne : root.val ≠ v.val := fun h => v.property ((mem_componentEndpoints root _).mp (h ▸ hm))
  have hlt : root.val < v.val := by
    apply lt_of_le_of_ne _ hne
    change root.val.val ≤ v.val.val
    omega
  have hpos := (lt_cut_iff_rank_lt hm).mp hlt
  rw [lt_cut_iff_rank_lt ((mem_componentEndpoints root _).mpr ha)]
  change cutRank s a < cutRank s v.val ↔ cutRank s a ≤ cutRank s v.val - 1
  omega

/-- Chords in distinct gap blocks have separated endpoints, so they cannot cross. -/
theorem different_gaps_not_crossing {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) {a b : Chord m}
    (ha : ¬ componentEndpoint root a.val) (hb : ¬ componentEndpoint root b.val)
    (hne : gapIndex hroot ⟨a.val, ha⟩ ≠ gapIndex hroot ⟨b.val, hb⟩) :
    ¬ (crossingGraph m).Adj a b := by
  have separated {x y : Chord m} (hx : ¬ componentEndpoint root x.val)
      (hy : ¬ componentEndpoint root y.val)
      (hxy : gapIndex hroot ⟨x.val, hx⟩ < gapIndex hroot ⟨y.val, hy⟩) :
      m.val x.val < y.val := by
    let u : {v // ¬ componentEndpoint root v} :=
      ⟨m.val x.val, fun h => hx ((componentEndpoint_partner_iff root x.val).mp h)⟩
    have hu : gapIndex hroot u = gapIndex hroot ⟨x.val, hx⟩ :=
      gapIndex_partner hroot ⟨x.val, hx⟩
    exact gapIndex_lt_implies_lt hroot (v := u) (w := ⟨y.val, hy⟩) (hu.symm ▸ hxy)
  have hsep : m.val a.val < b.val ∨ m.val b.val < a.val :=
    (lt_or_gt_of_ne hne).elim (fun h => Or.inl (separated ha hb h))
      (fun h => Or.inr (separated hb ha h))
  intro h
  change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at h
  have ha' := a.property
  have hb' := b.property
  rcases hsep with hsep | hsep <;> rcases h with h | h <;> omega

/-- Fixed-point-free involutions that preserve a partition are equivalent to
independent fixed-point-free involutions on its fibers, including empty ones. -/
def matchingAlongFibers {V I : Type*} (block : V → I) :
    {f : V → V // Function.Involutive f ∧ (∀ v, f v ≠ v) ∧ ∀ v, block (f v) = block v} ≃
      (∀ i : I, {g : {v // block v = i} → {v // block v = i} //
        Function.Involutive g ∧ ∀ v, g v ≠ v}) where
  toFun f i := ⟨fun v => ⟨f.val v.val, (f.property.2.2 v.val).trans v.property⟩,
    fun v => Subtype.ext (f.property.1 v.val),
    fun v h => f.property.2.1 v.val (congrArg Subtype.val h)⟩
  invFun g := by
    let localValue (v : V) := (g (block v)).val ⟨v, rfl⟩
    let f (v : V) := (localValue v).val
    have hb (v) : block (f v) = block v := (localValue v).property
    refine ⟨f, ?_, ?_, hb⟩
    · intro v
      have he : ∀ (i : I) (w : {x // block x = i}), f w.val = ((g i).val w).val := by
        intro i w
        obtain ⟨w, hw⟩ := w
        subst i
        rfl
      have hi := (g (block v)).property.1 ⟨v, rfl⟩
      exact (he (block v) (localValue v)).trans (congrArg Subtype.val hi)
    · intro v h
      exact (g (block v)).property.2 ⟨v, rfl⟩ (Subtype.ext h)
  left_inv f := by
    apply Subtype.ext
    rfl
  right_inv g := by
    funext i
    apply Subtype.ext
    funext v
    apply Subtype.ext
    obtain ⟨v, hv⟩ := v
    subst i
    rfl

@[simp] theorem matchingAlongFibers_forward_apply {V I : Type*} (block : V → I)
    {f : V → V} (hf : Function.Involutive f) (hne : ∀ v, f v ≠ v)
    (hblock : ∀ v, block (f v) = block v) (i : I)
    (v : {x // block x = i}) :
    ((matchingAlongFibers block ⟨f, hf, hne, hblock⟩) i).val v =
      ⟨f v.val, (hblock v.val).trans v.property⟩ := rfl

@[simp] theorem matchingAlongFibers_inverse_apply {V I : Type*} (block : V → I)
    (g : ∀ i : I, {v : {x // block x = i} → {x // block x = i} //
      Function.Involutive v ∧ ∀ x, v x ≠ x}) (v : V) :
    ((matchingAlongFibers block).symm g).val v =
      ((g (block v)).val ⟨v, rfl⟩).val := rfl

/-- The root occupies the `none` block. The other blocks are numbered gaps. -/
noncomputable def matchingBlock {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) (v : Fin (2 * n)) : Option (Fin (componentEndpoints root).card) := by
  classical
  exact if h : componentEndpoint root v then none else some (gapIndex hroot ⟨v, h⟩)

theorem matchingBlock_partner {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) (v : Fin (2 * n)) :
    matchingBlock hroot (m.val v) = matchingBlock hroot v := by
  classical
  by_cases h : componentEndpoint root v
  · simp [matchingBlock, h, (componentEndpoint_partner_iff root v).mpr h]
  · have hp : ¬ componentEndpoint root (m.val v) :=
      fun hv => h ((componentEndpoint_partner_iff root v).mp hv)
    simpa only [matchingBlock, dif_neg h, dif_neg hp, Option.some.injEq] using
      gapIndex_partner hroot ⟨v, h⟩

/-- The fiber decomposition of a matching, using its original endpoint layout. -/
noncomputable def matchingOnRootAndGaps {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) :=
  matchingAlongFibers (matchingBlock hroot)
    ⟨m.val, m.property.1, m.property.2, matchingBlock_partner hroot⟩

theorem reconstruct_matchingOnRootAndGaps {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) :
    ((matchingAlongFibers (matchingBlock hroot)).symm
      (matchingOnRootAndGaps hroot)).val = m.val :=
  congrArg Subtype.val ((matchingAlongFibers (matchingBlock hroot)).symm_apply_apply
    ⟨m.val, m.property.1, m.property.2, matchingBlock_partner hroot⟩)

/-- A finite partition preserved by a matching has even fibers, and the
numbers of pairs in those fibers sum to the total number of pairs. -/
theorem matching_fiber_sizes {V I : Type*} [LinearOrder V] [Fintype V] [Fintype I]
    (block : V → I) [∀ i : I, Fintype {v // block v = i}]
    (f : V → V) (hf : Function.Involutive f) (hne : ∀ v, f v ≠ v)
    (hblock : ∀ v, block (f v) = block v) :
    ∃ sizes : I → ℕ, (∀ i, Fintype.card {v // block v = i} = 2 * sizes i) ∧
      Fintype.card V = 2 * ∑ i, sizes i := by
  let locals := matchingAlongFibers block ⟨f, hf, hne, hblock⟩
  have h (i : I) : ∃ k : ℕ, Fintype.card {v // block v = i} = 2 * k := by
    obtain ⟨k, hk⟩ := even_card_of_matching (locals i).val
      (locals i).property.1 (locals i).property.2
    exact ⟨k, hk.trans (Nat.two_mul k).symm⟩
  choose sizes hs using h
  refine ⟨sizes, hs, ?_⟩
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv block), Fintype.card_sigma]
  simp only [hs, Finset.mul_sum]

/-- At the root of a chord diagram, the root size and the sizes of the
individual gaps add up to the original chord count. -/
theorem root_gap_chord_count {n : ℕ} {m : Matching n} {root : Chord m}
    (hroot : root.val.val = 0) :
    ∃ (k : ℕ) (sizes : Fin (componentEndpoints root).card → ℕ),
      (componentEndpoints root).card = 2 * k ∧
      (∀ i, Fintype.card {v // matchingBlock hroot v = some i} = 2 * sizes i) ∧
      n = k + ∑ i, sizes i := by
  classical
  obtain ⟨sizes, hs, htotal⟩ := matching_fiber_sizes (matchingBlock hroot)
    m.val m.property.1 m.property.2 (matchingBlock_partner hroot)
  have he : {v // matchingBlock hroot v = none} ≃
      ↥(componentEndpoints root) :=
    Equiv.subtypeEquivRight (fun v => by
      by_cases hv : componentEndpoint root v <;> simp [matchingBlock, hv])
  have hcard := Fintype.card_congr he
  rw [Fintype.card_coe, hs none] at hcard
  refine ⟨sizes none, fun i => sizes (some i), hcard.symm, fun i => hs (some i), ?_⟩
  change n = sizes none + ∑ i, sizes (some i)
  rw [Fintype.card_fin, Fintype.sum_option] at htotal
  omega

/-- Each block starts with one root endpoint, followed by the endpoints in its gap. -/
abbrev InsertionEndpoints {k : ℕ} (sizes : Fin (2 * k) → ℕ) :=
  Lex (Σ i : Fin (2 * k), Fin (2 * sizes i + 1))

/-- Number the interleaved endpoints consecutively in their lexicographic order. -/
noncomputable def insertionOrder {k : ℕ} (sizes : Fin (2 * k) → ℕ) :
    Fin (2 * (k + ∑ i, sizes i)) ≃o InsertionEndpoints sizes :=
  monoEquivOfFin _ (by
    change Fintype.card (Σ i : Fin (2 * k), Fin (2 * sizes i + 1)) = _
    simp [Fintype.card_sigma, Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_add, Nat.add_comm])

def insertionPartner {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (x : InsertionEndpoints sizes) : InsertionEndpoints sizes :=
  let p := ofLex x
  Fin.cases (toLex ⟨root.val p.1, 0⟩)
    (fun j => toLex ⟨p.1, ((gaps p.1).val j).succ⟩) p.2

@[simp] theorem insertionPartner_root {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (i : Fin (2 * k)) :
    insertionPartner root gaps (toLex ⟨i, 0⟩) = toLex ⟨root.val i, 0⟩ := rfl

@[simp] theorem insertionPartner_gap {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (i : Fin (2 * k))
    (j : Fin (2 * sizes i)) :
    insertionPartner root gaps (toLex ⟨i, j.succ⟩) =
      toLex ⟨i, ((gaps i).val j).succ⟩ := rfl

/-- Insert every gap matching after its root endpoint to obtain a matching with
the specified total number of chords. -/
noncomputable def insertGapMatchings {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) :
    Matching (k + ∑ i, sizes i) := by
  let e := insertionOrder sizes
  let f := insertionPartner root gaps
  have involutive : Function.Involutive f := by
    intro x
    have hx : toLex (ofLex x) = x := rfl
    rw [← hx]
    generalize ofLex x = p
    obtain ⟨i, j⟩ := p
    change f (f (toLex ⟨i, j⟩)) = toLex ⟨i, j⟩
    refine Fin.cases ?_ (fun t => ?_) j
    · change insertionPartner root gaps (insertionPartner root gaps (toLex ⟨i, 0⟩)) = _
      simp only [insertionPartner_root]
      exact congrArg (fun a : Fin (2 * k) =>
        (toLex ⟨a, 0⟩ : InsertionEndpoints sizes)) (root.property.1 i)
    · change insertionPartner root gaps (insertionPartner root gaps (toLex ⟨i, t.succ⟩)) = _
      simp only [insertionPartner_gap, (gaps i).property.1 t]
  have noFixed (x : InsertionEndpoints sizes) : f x ≠ x := by
    have hx : toLex (ofLex x) = x := rfl
    rw [← hx]
    generalize ofLex x = p
    obtain ⟨i, j⟩ := p
    change f (toLex ⟨i, j⟩) ≠ toLex ⟨i, j⟩
    refine Fin.cases ?_ (fun t => ?_) j
    · intro h
      exact root.property.2 i (congrArg (fun x => (ofLex x).1) h)
    · intro h
      have he := congrArg (fun x : InsertionEndpoints sizes => (ofLex x).2.val) h
      exact (gaps i).property.2 t (Fin.ext (by
        change ((gaps i).val t).val + 1 = t.val + 1 at he
        omega))
  refine ⟨fun j => e.symm (f (e j)), ?_, ?_⟩
  · intro j
    simp only [OrderIso.apply_symm_apply, involutive (e j), OrderIso.symm_apply_apply]
  · intro j hj
    exact noFixed (e j) (by simpa only [OrderIso.apply_symm_apply] using congrArg e hj)

theorem insertGapMatchings_partner {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (j : Fin (2 * (k + ∑ i, sizes i))) :
    insertionOrder sizes ((insertGapMatchings root gaps).val j) =
      insertionPartner root gaps (insertionOrder sizes j) :=
  (insertionOrder sizes).apply_symm_apply _

/-- Reassemble local matchings in any order-preserving realization of the
insertion layout. The total-size equality identifies the two label types. -/
theorem insertGapMatchings_eq_of_layout {n k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (m : Matching n)
    (size_eq : n = k + ∑ i, sizes i)
    (layout : InsertionEndpoints sizes ≃o Fin (2 * n))
    (root_partner : ∀ i, m.val (layout (toLex ⟨i, 0⟩)) =
      layout (toLex ⟨root.val i, 0⟩))
    (gap_partner : ∀ i j, m.val (layout (toLex ⟨i, j.succ⟩)) =
      layout (toLex ⟨i, ((gaps i).val j).succ⟩)) :
    ∀ j, m.val (Fin.cast (congrArg (2 * ·) size_eq.symm) j) =
      Fin.cast (congrArg (2 * ·) size_eq.symm) ((insertGapMatchings root gaps).val j) := by
  let castLabels : Fin (2 * (k + ∑ i, sizes i)) ≃o Fin (2 * n) :=
    { toEquiv := finCongr (congrArg (2 * ·) size_eq.symm)
      map_rel_iff' := by intros; rfl }
  have horder : (insertionOrder sizes).trans layout = castLabels := Subsingleton.elim _ _
  have hl (j : Fin (2 * (k + ∑ i, sizes i))) :
      layout (insertionOrder sizes j) = Fin.cast (congrArg (2 * ·) size_eq.symm) j :=
    congrArg (fun e : Fin (2 * (k + ∑ i, sizes i)) ≃o Fin (2 * n) => e j) horder
  intro j
  rw [← hl j, ← hl ((insertGapMatchings root gaps).val j), insertGapMatchings_partner]
  generalize insertionOrder sizes j = x
  have hx : toLex (ofLex x) = x := rfl
  rw [← hx]
  generalize ofLex x = p
  obtain ⟨i, t⟩ := p
  refine Fin.cases ?_ (fun u => ?_) t
  · exact root_partner i
  · exact gap_partner i u

noncomputable def insertedRootLabel {k : ℕ} (sizes : Fin (2 * k) → ℕ) (i : Fin (2 * k)) :=
  (insertionOrder sizes).symm (toLex ⟨i, 0⟩)

noncomputable def insertedGapLabel {k : ℕ} (sizes : Fin (2 * k) → ℕ)
    (i : Fin (2 * k)) (j : Fin (2 * sizes i)) :=
  (insertionOrder sizes).symm (toLex ⟨i, j.succ⟩)

theorem insertedRootLabel_lt_gap_iff {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (a i : Fin (2 * k)) (j : Fin (2 * sizes i)) :
    insertedRootLabel sizes a < insertedGapLabel sizes i j ↔ a ≤ i := by
  unfold insertedRootLabel insertedGapLabel
  rw [(insertionOrder sizes).symm.lt_iff_lt, Sigma.Lex.lt_def]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases lt_or_eq_of_le h with h | rfl
    · exact Or.inl h
    · exact Or.inr ⟨rfl, Fin.succ_pos j⟩

/-- In an inserted matching, no root chord crosses a chord in a gap. -/
theorem inserted_root_gap_not_crossing {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (a : Chord (insertGapMatchings root gaps)) (b : Chord (insertGapMatchings root gaps))
    (r i : Fin (2 * k)) (j : Fin (2 * sizes i))
    (ha : a.val = insertedRootLabel sizes r) (hb : b.val = insertedGapLabel sizes i j) :
    ¬ (crossingGraph (insertGapMatchings root gaps)).Adj a b := by
  let m := insertGapMatchings root gaps
  have hr : m.val a.val = insertedRootLabel sizes (root.val r) := by
    apply (insertionOrder sizes).injective
    rw [insertGapMatchings_partner, ha]
    simp [insertedRootLabel]
  have hg : m.val b.val = insertedGapLabel sizes i ((gaps i).val j) := by
    apply (insertionOrder sizes).injective
    rw [insertGapMatchings_partner, hb]
    simp [insertedGapLabel]
  intro h
  change (a.val < b.val ∧ b.val < m.val a.val ∧ m.val a.val < m.val b.val) ∨
    (b.val < a.val ∧ a.val < m.val b.val ∧ m.val b.val < m.val a.val) at h
  rw [hr, hg, ha, hb] at h
  rcases h with ⟨_, h₁, h₂⟩ | ⟨h₁, h₂, _⟩
  · exact (not_lt_of_ge ((insertedRootLabel_lt_gap_iff _ _ _).mpr
      ((insertedRootLabel_lt_gap_iff _ _ _).mp h₂)).le) h₁
  · exact (not_lt_of_ge ((insertedRootLabel_lt_gap_iff _ _ _).mpr
      ((insertedRootLabel_lt_gap_iff _ _ _).mp h₂)).le) h₁

/-- Every inserted endpoint is either a root endpoint or belongs to a gap. -/
theorem inserted_label_cases {k : ℕ} (sizes : Fin (2 * k) → ℕ)
    (v : Fin (2 * (k + ∑ i, sizes i))) :
    (∃ i, v = insertedRootLabel sizes i) ∨
    (∃ i j, v = insertedGapLabel sizes i j) := by
  generalize hp : ofLex (insertionOrder sizes v) = p
  obtain ⟨i, p⟩ := p
  have he : insertionOrder sizes v = toLex ⟨i, p⟩ := congrArg toLex hp
  have hv := congrArg (insertionOrder sizes).symm he
  rw [OrderIso.symm_apply_apply] at hv
  clear hp he
  revert hv
  refine Fin.cases ?_ (fun j => ?_) p
  · intro h
    exact Or.inl ⟨i, h⟩
  · intro h
    exact Or.inr ⟨i, j, h⟩

/-- Any crossing walk starting in the root matching stays in the root matching. -/
theorem inserted_reachable_stays_root {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    {a b : Chord (insertGapMatchings root gaps)}
    (hr : ∃ r, a.val = insertedRootLabel sizes r)
    (hw : (crossingGraph (insertGapMatchings root gaps)).Reachable a b) :
    ∃ r, b.val = insertedRootLabel sizes r := by
  let P (a : Chord (insertGapMatchings root gaps)) := ∃ r, a.val = insertedRootLabel sizes r
  have step {x y : Chord (insertGapMatchings root gaps)}
      (hxy : (crossingGraph (insertGapMatchings root gaps)).Adj x y) : P x → P y := by
    rintro ⟨r, hx⟩
    rcases inserted_label_cases sizes y.val with hy | ⟨i, j, hy⟩
    · exact hy
    · exact (inserted_root_gap_not_crossing root gaps x y r i j hx hy hxy).elim
  have edge {x y : Chord (insertGapMatchings root gaps)}
      (hxy : (crossingGraph (insertGapMatchings root gaps)).Adj x y) : P x ↔ P y :=
    ⟨step hxy, step hxy.symm⟩
  obtain ⟨w⟩ := hw
  exact (constant_on_walk P (fun {x y} h => @edge x y h) w).mp hr

theorem insertedRootLabel_lt_iff {k : ℕ} (sizes : Fin (2 * k) → ℕ)
    (i j : Fin (2 * k)) :
    insertedRootLabel sizes i < insertedRootLabel sizes j ↔ i < j := by
  unfold insertedRootLabel
  rw [(insertionOrder sizes).symm.lt_iff_lt, Sigma.Lex.lt_def]
  constructor
  · rintro (h | ⟨he, h⟩)
    · exact h
    · change i = j at he
      subst j
      simp at h
  · exact Or.inl

theorem insertedRootLabel_partner {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (i : Fin (2 * k)) :
    (insertGapMatchings root gaps).val (insertedRootLabel sizes i) =
      insertedRootLabel sizes (root.val i) := by
  apply (insertionOrder sizes).injective
  rw [insertGapMatchings_partner]
  simp [insertedRootLabel]

noncomputable def insertedRootChord {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (a : Chord root) :
    Chord (insertGapMatchings root gaps) :=
  ⟨insertedRootLabel sizes a.val, by
    rw [insertedRootLabel_partner]
    exact (insertedRootLabel_lt_iff _ _ _).mpr a.property⟩

/-- Insertion preserves crossings between root chords. -/
noncomputable def insertedRootHom {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) :
    crossingGraph root →g crossingGraph (insertGapMatchings root gaps) where
  toFun := insertedRootChord root gaps
  map_rel' {a b} h := by
    change (_ ∧ _ ∧ _) ∨ (_ ∧ _ ∧ _) at h
    change (insertedRootLabel sizes a.val < insertedRootLabel sizes b.val ∧
      insertedRootLabel sizes b.val < _ ∧ _ < _) ∨
      (insertedRootLabel sizes b.val < insertedRootLabel sizes a.val ∧
      insertedRootLabel sizes a.val < _ ∧ _ < _)
    simp only [insertedRootChord, insertedRootLabel_partner, insertedRootLabel_lt_iff]
    exact h

/-- The connected input root matching is exactly one component after insertion. -/
theorem inserted_reachable_iff_root {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hc : (crossingGraph root).Connected) (a : Chord root)
    (b : Chord (insertGapMatchings root gaps)) :
    (crossingGraph (insertGapMatchings root gaps)).Reachable (insertedRootChord root gaps a) b ↔
      ∃ c : Chord root, insertedRootChord root gaps c = b := by
  constructor
  · intro h
    obtain ⟨r, hr⟩ := inserted_reachable_stays_root root gaps
      ⟨a.val, rfl⟩ h
    have hb := b.property
    rw [hr, insertedRootLabel_partner, insertedRootLabel_lt_iff] at hb
    exact ⟨⟨r, hb⟩, Subtype.ext hr.symm⟩
  · rintro ⟨c, rfl⟩
    exact (hc.preconnected a c).map (insertedRootHom root gaps)

/-- The first input root endpoint is still the first endpoint after insertion. -/
theorem insertedRootLabel_zero {k : ℕ} (sizes : Fin (2 * k) → ℕ)
    (i : Fin (2 * k)) (hi : i.val = 0) : (insertedRootLabel sizes i).val = 0 := by
  let v : Fin (2 * (k + ∑ j, sizes j)) := ⟨0, by have := i.isLt; omega⟩
  have hle : insertedRootLabel sizes i ≤ v := by
    rcases inserted_label_cases sizes v with ⟨r, hr⟩ | ⟨r, j, hr⟩
    · rw [hr]
      by_contra! hh
      have h := (insertedRootLabel_lt_iff sizes r i).mp hh
      change r.val < i.val at h
      omega
    · rw [hr]
      apply le_of_lt ((insertedRootLabel_lt_gap_iff i r j).mpr ?_)
      change i.val ≤ r.val
      omega
  change (insertedRootLabel sizes i).val ≤ 0 at hle
  omega

theorem inserted_componentEndpoint_iff {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hc : (crossingGraph root).Connected) (a : Chord root)
    (v : Fin (2 * (k + ∑ i, sizes i))) :
    componentEndpoint (insertedRootChord root gaps a) v ↔
      ∃ i, v = insertedRootLabel sizes i := by
  constructor
  · rintro ⟨b, hb, hv⟩
    obtain ⟨c, rfl⟩ := (inserted_reachable_iff_root root gaps hc a b).mp hb
    rcases hv with hv | hv
    · exact ⟨c.val, hv⟩
    · exact ⟨root.val c.val, hv.trans (insertedRootLabel_partner root gaps c.val)⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨c, hi⟩ := chord_representative root i
    refine ⟨insertedRootChord root gaps c, (inserted_reachable_iff_root root gaps hc a _).mpr
      ⟨c, rfl⟩, ?_⟩
    rcases hi with hi | hi
    · exact Or.inl (congrArg (insertedRootLabel sizes) hi)
    · exact Or.inr ((congrArg (insertedRootLabel sizes) hi).trans
        (insertedRootLabel_partner root gaps c.val).symm)

/-- Recover the index of an inserted gap from the rank among the root endpoints. -/
theorem inserted_gapRank {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hc : (crossingGraph root).Connected) (a : Chord root)
    (i : Fin (2 * k)) (j : Fin (2 * sizes i)) :
    cutRank (componentEndpoints (insertedRootChord root gaps a)) (insertedGapLabel sizes i j)
      = i.val + 1 := by
  classical
  have hinj : Function.Injective (insertedRootLabel sizes) := by
    intro u v h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (ne_of_lt ((insertedRootLabel_lt_iff sizes u v).mpr hlt)) h
    · exact (ne_of_lt ((insertedRootLabel_lt_iff sizes v u).mpr hlt)) h.symm
  have hset :
      (componentEndpoints (insertedRootChord root gaps a)).filter
          (· < insertedGapLabel sizes i j) =
        (Finset.Iic i).image (insertedRootLabel sizes) := by
    ext v
    simp only [Finset.mem_filter, mem_componentEndpoints, Finset.mem_image, Finset.mem_Iic]
    constructor
    · rintro ⟨hroot, hlt⟩
      obtain ⟨r, rfl⟩ := (inserted_componentEndpoint_iff root gaps hc a v).mp hroot
      exact ⟨r, (insertedRootLabel_lt_gap_iff r i j).mp hlt, rfl⟩
    · rintro ⟨r, hr, rfl⟩
      exact ⟨(inserted_componentEndpoint_iff root gaps hc a _).mpr ⟨r, rfl⟩,
        (insertedRootLabel_lt_gap_iff r i j).mpr hr⟩
  rw [cutRank, hset, Finset.card_image_of_injective _ hinj, Fin.card_Iic]

/-- The recovered gap fiber consists of exactly the labels inserted in that gap. -/
theorem inserted_gapFiber_iff {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hc : (crossingGraph root).Connected) (a : Chord root)
    (i : Fin (2 * k)) (v : Fin (2 * (k + ∑ i, sizes i))) :
    (¬ componentEndpoint (insertedRootChord root gaps a) v ∧
      cutRank (componentEndpoints (insertedRootChord root gaps a)) v = i.val + 1) ↔
      ∃ j, v = insertedGapLabel sizes i j := by
  constructor
  · rintro ⟨hout, hrank⟩
    rcases inserted_label_cases sizes v with ⟨r, hr⟩ | ⟨r, j, rfl⟩
    · exact (hout ((inserted_componentEndpoint_iff root gaps hc a v).mpr ⟨r, hr⟩)).elim
    · rw [inserted_gapRank root gaps hc a r j] at hrank
      have he : r = i := Fin.ext (Nat.add_right_cancel hrank)
      subst r
      exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    refine ⟨?_, inserted_gapRank root gaps hc a i j⟩
    intro hh
    obtain ⟨r, hr⟩ := (inserted_componentEndpoint_iff root gaps hc a _).mp hh
    have he := congrArg (insertionOrder sizes) hr
    simp only [insertedGapLabel, insertedRootLabel, OrderIso.apply_symm_apply] at he
    have hs := congrArg (fun x : InsertionEndpoints sizes => (ofLex x).2.val) he
    change j.val + 1 = 0 at hs
    omega

theorem insertedGapLabel_partner {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (i : Fin (2 * k)) (j : Fin (2 * sizes i)) :
    (insertGapMatchings root gaps).val (insertedGapLabel sizes i j) =
      insertedGapLabel sizes i ((gaps i).val j) := by
  apply (insertionOrder sizes).injective
  rw [insertGapMatchings_partner]
  simp [insertedGapLabel]

theorem insertedGapLabel_lt_of_index_lt {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    {i r : Fin (2 * k)} (h : i < r) (j : Fin (2 * sizes i)) (t : Fin (2 * sizes r)) :
    insertedGapLabel sizes i j < insertedGapLabel sizes r t :=
  (insertionOrder sizes).symm.strictMono (Sigma.Lex.left _ _ h)

/-- Chords taken from different inserted gaps cannot cross. -/
theorem inserted_distinct_gaps_not_crossing {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (a b : Chord (insertGapMatchings root gaps)) {i r : Fin (2 * k)} (hne : i ≠ r)
    (j : Fin (2 * sizes i)) (t : Fin (2 * sizes r))
    (ha : a.val = insertedGapLabel sizes i j) (hb : b.val = insertedGapLabel sizes r t) :
    ¬ (crossingGraph (insertGapMatchings root gaps)).Adj a b := by
  let m := insertGapMatchings root gaps
  have ap : m.val a.val = insertedGapLabel sizes i ((gaps i).val j) := by
    rw [ha, insertedGapLabel_partner]
  have bp : m.val b.val = insertedGapLabel sizes r ((gaps r).val t) := by
    rw [hb, insertedGapLabel_partner]
  have sep : m.val a.val < b.val ∨ m.val b.val < a.val := by
    rw [ap, bp, ha, hb]
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (insertedGapLabel_lt_of_index_lt h _ _)
    · exact Or.inr (insertedGapLabel_lt_of_index_lt h _ _)
  intro h
  change (a.val < b.val ∧ b.val < m.val a.val ∧ m.val a.val < m.val b.val) ∨
    (b.val < a.val ∧ a.val < m.val b.val ∧ m.val b.val < m.val a.val) at h
  rcases sep with hab | hba
  · rcases h with h | h
    · exact (lt_asymm hab h.2.1)
    · exact (lt_asymm h.1 (a.property.trans hab))
  · rcases h with h | h
    · exact (lt_asymm h.1 (b.property.trans hba))
    · exact (lt_asymm hba h.2.1)

/-- An increasing map commuting with partner maps reflects and preserves crossings. -/
theorem crossing_iff_of_orderEmbedding {n k : ℕ} {m : Matching n} {q : Matching k}
    (e : Fin (2 * k) ↪o Fin (2 * n)) (hp : ∀ v, m.val (e v) = e (q.val v))
    (a b : Chord m) (x y : Fin (2 * k)) (ha : a.val = e x) (hb : b.val = e y) :
    ∃ ax bx : Chord q, ax.val = x ∧ bx.val = y ∧
      ((crossingGraph m).Adj a b ↔ (crossingGraph q).Adj ax bx) := by
  have hx := a.property
  have hy := b.property
  rw [ha, hp, e.lt_iff_lt] at hx
  rw [hb, hp, e.lt_iff_lt] at hy
  refine ⟨⟨x, hx⟩, ⟨y, hy⟩, rfl, rfl, ?_⟩
  change (a.val < b.val ∧ b.val < m.val a.val ∧ m.val a.val < m.val b.val) ∨
    (b.val < a.val ∧ a.val < m.val b.val ∧ m.val b.val < m.val a.val) ↔
    (x < y ∧ y < q.val x ∧ q.val x < q.val y) ∨
    (y < x ∧ x < q.val y ∧ q.val y < q.val x)
  rw [ha, hb, hp x, hp y]
  simp only [e.lt_iff_lt]

private theorem no_inserted_triangle_of_same_block {n k : ℕ}
    {m : Matching n} {q : Matching k} (e : Fin (2 * k) ↪o Fin (2 * n))
    (hp : ∀ v, m.val (e v) = e (q.val v)) (hq : (crossingGraph q).CliqueFree 3)
    (a b c : Chord m) (x y z : Fin (2 * k))
    (ha : a.val = e x) (hb : b.val = e y) (hc : c.val = e z)
    (hab : (crossingGraph m).Adj a b) (hac : (crossingGraph m).Adj a c)
    (hbc : (crossingGraph m).Adj b c) : False := by
  classical
  obtain ⟨x', y', hx, hy, hxy⟩ := crossing_iff_of_orderEmbedding e hp a b x y ha hb
  obtain ⟨x'', z', hx', hz, hxz⟩ := crossing_iff_of_orderEmbedding e hp a c x z ha hc
  obtain ⟨y'', z'', hy', hz', hyz⟩ := crossing_iff_of_orderEmbedding e hp b c y z hb hc
  have ex : x'' = x' := Subtype.ext (hx'.trans hx.symm)
  have ey : y'' = y' := Subtype.ext (hy'.trans hy.symm)
  have ez : z'' = z' := Subtype.ext (hz'.trans hz.symm)
  exact hq {x', y', z'} (SimpleGraph.is3Clique_triple_iff.mpr
    ⟨hxy.mp hab, ex ▸ hxz.mp hac, ey ▸ ez ▸ hyz.mp hbc⟩)

/-- Inserting triangle-free gap matchings into a triangle-free root matching
cannot create a triple of pairwise crossing chords. -/
theorem insertGapMatchings_cliqueFree {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hr : (crossingGraph root).CliqueFree 3)
    (hg : ∀ i, (crossingGraph (gaps i)).CliqueFree 3) :
    (crossingGraph (insertGapMatchings root gaps)).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases inserted_label_cases sizes a.val with ⟨x, ha⟩ | ⟨i, x, ha⟩
  · have lift (v : Chord (insertGapMatchings root gaps))
        (h : (crossingGraph (insertGapMatchings root gaps)).Adj a v) :
        ∃ y, v.val = insertedRootLabel sizes y := by
      rcases inserted_label_cases sizes v.val with hv | ⟨i, y, hv⟩
      · exact hv
      · exact (inserted_root_gap_not_crossing root gaps a v x i y ha hv h).elim
    obtain ⟨y, hb⟩ := lift b hab
    obtain ⟨z, hc⟩ := lift c hac
    let e := OrderEmbedding.ofStrictMono (insertedRootLabel sizes)
      (fun u v h => (insertedRootLabel_lt_iff sizes u v).mpr h)
    exact no_inserted_triangle_of_same_block e (insertedRootLabel_partner root gaps)
      hr a b c x y z ha hb hc hab hac hbc
  · have lift (v : Chord (insertGapMatchings root gaps))
        (h : (crossingGraph (insertGapMatchings root gaps)).Adj a v) :
        ∃ y, v.val = insertedGapLabel sizes i y := by
      rcases inserted_label_cases sizes v.val with ⟨r, hv⟩ | ⟨r, y, hv⟩
      · exact (inserted_root_gap_not_crossing root gaps v a r i x hv ha h.symm).elim
      · by_cases he : i = r
        · subst r
          exact ⟨y, hv⟩
        · exact (inserted_distinct_gaps_not_crossing root gaps a v he x y ha hv h).elim
    obtain ⟨y, hb⟩ := lift b hab
    obtain ⟨z, hc⟩ := lift c hac
    let e := OrderEmbedding.ofStrictMono (insertedGapLabel sizes i)
      (fun u v h => (insertionOrder sizes).symm.strictMono
        (Sigma.Lex.right _ _ (Fin.succ_lt_succ_iff.mpr h)))
    exact no_inserted_triangle_of_same_block e (insertedGapLabel_partner root gaps i)
      (hg i) a b c x y z ha hb hc hab hac hbc

/-- Relabeling the recovered gap in increasing order gives back the input
gap matching, including when the gap has no endpoints. -/
theorem inserted_gapMatching_recovers {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i))
    (hc : (crossingGraph root).Connected) (a : Chord root) (i : Fin (2 * k)) :
    ∃ e : Fin (2 * sizes i) ↪o Fin (2 * (k + ∑ r, sizes r)),
      (∀ v, (∃ j, e j = v) ↔
        ¬ componentEndpoint (insertedRootChord root gaps a) v ∧
          cutRank (componentEndpoints (insertedRootChord root gaps a)) v = i.val + 1) ∧
      ∃ closed : ∀ j, ∃ l, e l = (insertGapMatchings root gaps).val (e j),
        relabelMatching (insertGapMatchings root gaps) e closed = gaps i := by
  have mono : StrictMono (insertedGapLabel sizes i) := by
    intro j l h
    apply (insertionOrder sizes).symm.strictMono
    apply Sigma.Lex.right
    exact Fin.succ_lt_succ_iff.mpr h
  let e := OrderEmbedding.ofStrictMono (insertedGapLabel sizes i) mono
  refine ⟨e, ?_, ?_⟩
  · intro v
    rw [inserted_gapFiber_iff root gaps hc a i v]
    exact exists_congr fun j => eq_comm
  · have closed (j) : ∃ l, e l = (insertGapMatchings root gaps).val (e j) :=
      ⟨(gaps i).val j, (insertedGapLabel_partner root gaps i j).symm⟩
    refine ⟨closed, Subtype.ext (funext fun j => e.injective ?_)⟩
    exact (relabelMatching_partner _ e closed j).trans (insertedGapLabel_partner root gaps i j)

/-- An induced graph embedding onto the reachable vertices of a vertex has
connected domain. -/
theorem connected_of_embedding_range_component {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ↪g H) (root : W)
    (hr : ∀ w, (∃ v, e v = w) ↔ H.Reachable root w) : G.Connected := by
  obtain ⟨v, _⟩ := (hr root).mpr ⟨.nil⟩
  let : Nonempty V := ⟨v⟩
  have lift {x y : W} (walk : H.Walk x y) :
      ∀ a b : V, e a = x → e b = y → G.Reachable a b := by
    induction walk with
    | nil =>
      intro a b ha hb
      have he := e.injective (ha.trans hb.symm)
      subst b
      exact ⟨.nil⟩
    | @cons x z y h _ ih =>
      intro a b ha hb
      have hx := (hr x).mp ⟨a, ha⟩
      obtain ⟨c, hc⟩ := (hr z).mpr (hx.trans h.reachable)
      have he : H.Adj (e a) (e c) := by rwa [ha, hc]
      exact (e.map_rel_iff.mp he).reachable.trans (ih c b hc hb)
  refine ⟨fun a b => ?_⟩
  obtain ⟨walk⟩ := ((hr (e a)).mp ⟨a, rfl⟩).symm.trans ((hr (e b)).mp ⟨b, rfl⟩)
  exact lift walk a b rfl rfl

/-- The root component, restricted and relabeled in order, is a connected
matching with exactly the original component's endpoints. -/
theorem component_standardMatching_connected {n : ℕ} {m : Matching n} (root : Chord m) :
    ∃ (k : ℕ) (e : Fin (2 * k) ↪o Fin (2 * n)) (q : Matching k),
      (∀ v, (∃ i, e i = v) ↔ componentEndpoint root v) ∧
      (∀ i, e (q.val i) = m.val (e i)) ∧ (crossingGraph q).Connected ∧
      ((crossingGraph m).CliqueFree 3 → (crossingGraph q).CliqueFree 3) := by
  classical
  let V := {v // componentEndpoint root v}
  let : Fintype V := Fintype.ofFinite V
  let f : V → V := fun v => ⟨m.val v.val, (componentEndpoint_partner_iff root _).mpr v.property⟩
  have hf : Function.Involutive f := fun v => Subtype.ext (m.property.1 v.val)
  have hn : ∀ v, f v ≠ v := fun v h => m.property.2 v.val (congrArg Subtype.val h)
  obtain ⟨k, hk⟩ := even_card_of_matching f hf hn
  let iso : Fin (2 * k) ≃o V := monoEquivOfFin V (hk.trans (Nat.two_mul k).symm)
  let e : Fin (2 * k) ↪o Fin (2 * n) := iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hr (v) : (∃ i, e i = v) ↔ componentEndpoint root v := by
    constructor
    · rintro ⟨i, rfl⟩
      exact (iso i).property
    · intro hv
      exact ⟨iso.symm ⟨v, hv⟩, congrArg Subtype.val (iso.apply_symm_apply ⟨v, hv⟩)⟩
  have hc (i) : ∃ j, e j = m.val (e i) := (hr _).mpr (f (iso i)).property
  let q := relabelMatching m e hc
  let E := relabelMatching_crossingEmbedding m e hc
  refine ⟨k, e, q, hr, relabelMatching_partner m e hc, ?_, ?_⟩
  · apply connected_of_embedding_range_component E root
    intro a
    constructor
    · rintro ⟨b, rfl⟩
      obtain ⟨d, hd, h⟩ := (iso b.val).property
      have he : E b = d := by
        by_contra hne
        obtain ⟨h₁, h₂, _, _⟩ := disjoint_endpoints hne
        exact h.elim h₁ h₂
      exact he.symm ▸ hd
    · intro ha
      obtain ⟨i, hi⟩ := (hr a.val).mpr ⟨a, ha, Or.inl rfl⟩
      have hi' : i < q.val i := by
        apply e.lt_iff_lt.mp
        rw [relabelMatching_partner m e hc, hi]
        exact a.property
      exact ⟨⟨i, hi'⟩, Subtype.ext hi⟩
  · intro hm
    by_contra hq
    have htop := (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp hq
    exact (htop.trans E.isContained).not_cliqueFree hm

/-- Every nonempty labeled diagram has a connected standard root matching,
obtained from the component of the chord incident to endpoint zero. -/
theorem first_component_standardMatching {n : ℕ} (m : Matching n) (hn : 0 < n)
    (hm : (crossingGraph m).CliqueFree 3) :
    ∃ (root : Chord m) (k : ℕ) (e : Fin (2 * k) ↪o Fin (2 * n)) (q : Matching k),
      root.val.val = 0 ∧
      (∀ v, (∃ i, e i = v) ↔ componentEndpoint root v) ∧
      (∀ i, e (q.val i) = m.val (e i)) ∧ (crossingGraph q).Connected ∧
      (crossingGraph q).CliqueFree 3 := by
  let zero : Fin (2 * n) := ⟨0, by omega⟩
  have hz : zero < m.val zero := by
    have hle : zero ≤ m.val zero := Nat.zero_le _
    exact lt_of_le_of_ne hle (m.property.2 zero).symm
  let root : Chord m := ⟨zero, hz⟩
  obtain ⟨k, e, q, hr, hp, hc, hf⟩ := component_standardMatching_connected root
  exact ⟨root, k, e, q, rfl, hr, hp, hc, hf hm⟩

/-- Simultaneous extraction of the connected root and all standard gap matchings,
with the gap indices and size identity used by insertion. -/
theorem root_gap_extraction {n : ℕ} {m : Matching n} (hn : 0 < n)
    (hm : (crossingGraph m).CliqueFree 3) :
    ∃ (root : Chord m) (hzero : root.val.val = 0) (k : ℕ)
      (hcard : (componentEndpoints root).card = 2 * k) (sizes : Fin (2 * k) → ℕ)
      (q : Matching k) (gaps : ∀ i, Matching (sizes i))
      (e : Fin (2 * k) ↪o Fin (2 * n))
      (g : ∀ i, Fin (2 * sizes i) ↪o Fin (2 * n)),
      n = k + ∑ i, sizes i ∧
      (crossingGraph q).Connected ∧ (crossingGraph q).CliqueFree 3 ∧
      (∀ i, (crossingGraph (gaps i)).CliqueFree 3) ∧
      (∀ v, (∃ j, e j = v) ↔ componentEndpoint root v) ∧
      (∀ i v, (∃ j, g i j = v) ↔ matchingBlock hzero v = some (Fin.cast hcard.symm i)) ∧
      (∀ j, e (q.val j) = m.val (e j)) ∧
      (∀ i j, g i ((gaps i).val j) = m.val (g i j)) := by
  classical
  obtain ⟨root, k, e, q, hz, hr, hp, hconn, hfree⟩ := first_component_standardMatching m hn hm
  have hcard : (componentEndpoints root).card = 2 * k := by
    let E : Fin (2 * k) ≃ ↥(componentEndpoints root) :=
      Equiv.ofBijective (fun j => ⟨e j, (mem_componentEndpoints _ _).mpr
        ((hr _).mp ⟨j, rfl⟩)⟩)
        ⟨fun _ _ h => e.injective (congrArg Subtype.val h), fun v => by
          obtain ⟨j, hj⟩ := (hr v.val).mpr ((mem_componentEndpoints _ _).mp v.property)
          exact ⟨j, Subtype.ext hj⟩⟩
    simpa only [Fintype.card_fin, Fintype.card_coe] using (Fintype.card_congr E).symm
  obtain ⟨l, s, hl, hs, htotal⟩ := root_gap_chord_count hz
  have heq : l = k := by omega
  let ix : Fin (2 * k) ≃ Fin (componentEndpoints root).card := finCongr hcard.symm
  let sizes (i : Fin (2 * k)) := s (ix i)
  have ht : n = k + ∑ i, sizes i := by
    rw [heq, ← ix.sum_comp s] at htotal
    exact htotal
  let V (i : Fin (2 * k)) := {v // matchingBlock hz v = some (ix i)}
  let iso (i : Fin (2 * k)) : Fin (2 * sizes i) ≃o V i :=
    monoEquivOfFin (V i) (hs (ix i))
  let g (i : Fin (2 * k)) : Fin (2 * sizes i) ↪o Fin (2 * n) :=
    (iso i).toOrderEmbedding.trans (OrderEmbedding.subtype _)
  have hgap (i v) : (∃ j, g i j = v) ↔ matchingBlock hz v = some (ix i) := by
    constructor
    · rintro ⟨j, rfl⟩
      exact (iso i j).property
    · intro hv
      exact ⟨(iso i).symm ⟨v, hv⟩, congrArg Subtype.val ((iso i).apply_symm_apply ⟨v, hv⟩)⟩
  have closed (i j) : ∃ t, g i t = m.val (g i j) :=
    (hgap i _).mpr ((matchingBlock_partner hz _).trans (iso i j).property)
  let gaps i := relabelMatching m (g i) (closed i)
  refine ⟨root, hz, k, hcard, sizes, q, gaps, e, g, ht, hconn, hfree, ?_, hr,
    hgap, hp, fun i => relabelMatching_partner m (g i) (closed i)⟩
  intro i
  by_contra hq
  have htop := (SimpleGraph.not_cliqueFree_iff_top_isContained 3).mp hq
  have htop' := htop.trans (relabelMatching_crossingEmbedding m (g i) (closed i)).isContained
  exact htop'.not_cliqueFree hm

/-- The endpoint labels from a root and its indexed gap fibers cover the whole
original diagram. This also handles zero-size fibers without choosing a point. -/
theorem root_gap_extraction_covers {n k : ℕ} {m : Matching n} {root : Chord m}
    (hz : root.val.val = 0) (hcard : (componentEndpoints root).card = 2 * k)
    (sizes : Fin (2 * k) → ℕ) (e : Fin (2 * k) ↪o Fin (2 * n))
    (g : ∀ i, Fin (2 * sizes i) ↪o Fin (2 * n))
    (hr : ∀ v, (∃ j, e j = v) ↔ componentEndpoint root v)
    (hg : ∀ i v, (∃ j, g i j = v) ↔ matchingBlock hz v = some (Fin.cast hcard.symm i)) :
    ∀ v, (∃ j, e j = v) ∨ ∃ i j, g i j = v := by
  classical
  intro v
  by_cases hv : componentEndpoint root v
  · exact Or.inl ((hr v).mpr hv)
  · let i := Fin.cast hcard (gapIndex hz ⟨v, hv⟩)
    have hi : matchingBlock hz v = some (Fin.cast hcard.symm i) := by
      simp [matchingBlock, hv, i]
    obtain ⟨j, hj⟩ := (hg i v).mpr hi
    exact Or.inr ⟨i, j, hj⟩

/-- The extracted labels realize the lexicographic insertion layout. -/
theorem root_gap_labels_strictMono {n k : ℕ} {m : Matching n} {root : Chord m}
    (hz : root.val.val = 0) (hcard : (componentEndpoints root).card = 2 * k)
    (sizes : Fin (2 * k) → ℕ) (e : Fin (2 * k) ↪o Fin (2 * n))
    (g : ∀ i, Fin (2 * sizes i) ↪o Fin (2 * n))
    (hr : ∀ v, (∃ j, e j = v) ↔ componentEndpoint root v)
    (hg : ∀ i v, (∃ j, g i j = v) ↔ matchingBlock hz v = some (Fin.cast hcard.symm i)) :
    StrictMono (fun x : InsertionEndpoints sizes =>
      Fin.cases (motive := fun _ => Fin (2 * n))
        (e (ofLex x).1) (g (ofLex x).1) (ofLex x).2) := by
  classical
  have member (i) : componentEndpoint root (e i) := (hr _).mp ⟨i, rfl⟩
  have rank (i) : cutRank (componentEndpoints root) (e i) = i.val :=
    cutRank_of_enumeration _ e (fun v => (hr v).trans (mem_componentEndpoints root v).symm) i
  have gap (i) (j : Fin (2 * sizes i)) : ∃ h : ¬ componentEndpoint root (g i j),
      gapIndex hz ⟨g i j, h⟩ = Fin.cast hcard.symm i := by
    have h := (hg i _).mp ⟨j, rfl⟩
    by_cases hm : componentEndpoint root (g i j)
    · simp [matchingBlock, hm] at h
    · exact ⟨hm, by simpa [matchingBlock, hm] using h⟩
  have mixed (a i) (j : Fin (2 * sizes i)) : e a < g i j ↔ a ≤ i := by
    obtain ⟨h, hi⟩ := gap i j
    rw [componentEndpoint_lt_gap_iff hz (member a) ⟨g i j, h⟩, rank, hi]
    rfl
  have reverseMixed (a i) (j : Fin (2 * sizes i)) (h : i < a) : g i j < e a := by
    apply lt_of_le_of_ne (le_of_not_gt fun ht => (not_le_of_gt h) ((mixed a i j).mp ht))
    intro he
    obtain ⟨hout, _⟩ := gap i j
    exact hout (he ▸ member a)
  intro x y h
  change Sigma.Lex (· < ·) (fun _ => (· < ·)) (ofLex x) (ofLex y) at h
  cases h with
  | @left i r p q hir =>
    change Fin.cases (motive := fun _ => Fin (2 * n)) (e i) (g i) p <
      Fin.cases (motive := fun _ => Fin (2 * n)) (e r) (g r) q
    refine Fin.cases ?_ (fun p' => ?_) p
    · refine Fin.cases (e.strictMono hir) (fun q' => (mixed i r q').mpr hir.le) q
    · refine Fin.cases (reverseMixed r i p' hir) (fun q' => ?_) q
      obtain ⟨hp, hep⟩ := gap i p'
      obtain ⟨hq, heq⟩ := gap r q'
      exact gapIndex_lt_implies_lt hz (v := ⟨g i p', hp⟩) (w := ⟨g r q', hq⟩)
        (by rw [hep, heq]; exact hir)
  | @right i p q hpq =>
    change Fin.cases (motive := fun _ => Fin (2 * n)) (e i) (g i) p <
      Fin.cases (motive := fun _ => Fin (2 * n)) (e i) (g i) q
    revert hpq
    refine Fin.cases ?_ (fun p' => ?_) p
    · refine Fin.cases ?_ (fun q' _ => (mixed i i q').mpr le_rfl) q
      exact fun h => (lt_irrefl _ h).elim
    · refine Fin.cases ?_ (fun q' h => (g i).strictMono (Fin.succ_lt_succ_iff.mp h)) q
      exact fun h => (Fin.not_lt_zero _ h).elim

/-- Every nonempty triangle-free matching is reconstructed by insertion from
standard connected root and gap matchings of the correct total size. -/
theorem exists_root_gap_insertion {n : ℕ} (m : Matching n) (hn : 0 < n)
    (hm : (crossingGraph m).CliqueFree 3) :
    ∃ (k : ℕ) (sizes : Fin (2 * k) → ℕ) (q : Matching k)
      (gaps : ∀ i, Matching (sizes i)) (ht : n = k + ∑ i, sizes i),
      (crossingGraph q).Connected ∧ (crossingGraph q).CliqueFree 3 ∧
      (∀ i, (crossingGraph (gaps i)).CliqueFree 3) ∧
      ∀ j, m.val (Fin.cast (congrArg (2 * ·) ht.symm) j) =
        Fin.cast (congrArg (2 * ·) ht.symm) ((insertGapMatchings q gaps).val j) := by
  obtain ⟨root, hz, k, hcard, sizes, q, gaps, e, g, ht, hconn, hfree, hgf, hr, hg, hp, hgp⟩ :=
    root_gap_extraction hn hm
  let layout (x : InsertionEndpoints sizes) : Fin (2 * n) :=
    Fin.cases (motive := fun _ => Fin (2 * n)) (e (ofLex x).1) (g (ofLex x).1) (ofLex x).2
  have mono : StrictMono layout := root_gap_labels_strictMono hz hcard sizes e g hr hg
  have surj : Function.Surjective layout := by
    intro v
    rcases root_gap_extraction_covers hz hcard sizes e g hr hg v with ⟨i, hi⟩ | ⟨i, j, hj⟩
    · exact ⟨toLex ⟨i, 0⟩, hi⟩
    · exact ⟨toLex ⟨i, j.succ⟩, hj⟩
  let E : InsertionEndpoints sizes ≃o Fin (2 * n) :=
    { toEquiv := Equiv.ofBijective layout ⟨mono.injective, surj⟩
      map_rel_iff' := mono.le_iff_le }
  exact ⟨k, sizes, q, gaps, ht, hconn, hfree, hgf,
    insertGapMatchings_eq_of_layout q gaps m ht E
      (fun i => (hp i).symm) (fun i j => (hgp i j).symm)⟩

/-- The chord incident to the first label of a nonempty matching. -/
def firstChord {n : ℕ} (m : Matching n) (hn : 0 < n) : Chord m :=
  let z : Fin (2 * n) := ⟨0, by omega⟩
  ⟨z, lt_of_le_of_ne (Nat.zero_le _) (m.property.2 z).symm⟩

theorem firstChord_insertGapMatchings {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (hk : 0 < k)
    (hn : 0 < k + ∑ i, sizes i) :
    firstChord (insertGapMatchings root gaps) hn = insertedRootChord root gaps (firstChord root hk) :=
  Subtype.ext (Fin.ext (insertedRootLabel_zero sizes (firstChord root hk).val rfl).symm)

/-- The root and each gap size can be read directly from the assembled matching. -/
theorem insertion_size_invariants {k : ℕ} {sizes : Fin (2 * k) → ℕ}
    (root : Matching k) (gaps : ∀ i, Matching (sizes i)) (hk : 0 < k)
    (hn : 0 < k + ∑ i, sizes i) (hc : (crossingGraph root).Connected) :
    let a := firstChord (insertGapMatchings root gaps) hn
    (componentEndpoints a).card = 2 * k ∧
    ∀ i : Fin (2 * k), Nat.card {v : Fin (2 * (k + ∑ i, sizes i)) //
      ¬ componentEndpoint a v ∧ cutRank (componentEndpoints a) v = i.val + 1} = 2 * sizes i := by
  dsimp only
  rw [firstChord_insertGapMatchings root gaps hk hn]
  classical
  let a := firstChord root hk
  let m := insertedRootChord root gaps a
  have rootSet : componentEndpoints m = Finset.univ.image (insertedRootLabel sizes) := by
    ext v
    simp only [mem_componentEndpoints, Finset.mem_image, Finset.mem_univ, true_and]
    exact (inserted_componentEndpoint_iff root gaps hc a v).trans
      (exists_congr fun i => eq_comm)
  have rootMono : StrictMono (insertedRootLabel sizes) :=
    fun i j h => (insertedRootLabel_lt_iff sizes i j).mpr h
  constructor
  · change (componentEndpoints m).card = _
    rw [rootSet, Finset.card_image_of_injective _ rootMono.injective, Finset.card_univ,
      Fintype.card_fin]
  · intro i
    have gm : StrictMono (insertedGapLabel sizes i) := fun _ _ h =>
      (insertionOrder sizes).symm.strictMono (Sigma.Lex.right _ _ (Fin.succ_lt_succ_iff.mpr h))
    let E : Fin (2 * sizes i) ≃ {v : Fin (2 * (k + ∑ i, sizes i)) //
        ¬ componentEndpoint m v ∧ cutRank (componentEndpoints m) v = i.val + 1} :=
      Equiv.ofBijective (fun j => ⟨insertedGapLabel sizes i j,
        (inserted_gapFiber_iff root gaps hc a i _).mpr ⟨j, rfl⟩⟩)
        ⟨fun _ _ h => gm.injective (congrArg Subtype.val h), fun v => by
          obtain ⟨j, hj⟩ := (inserted_gapFiber_iff root gaps hc a i v.val).mp v.property
          exact ⟨j, Subtype.ext hj.symm⟩⟩
    rw [← Nat.card_congr E, Nat.card_fin]

/-- With fixed block sizes, the inserted diagram determines all input partner maps. -/
theorem insertGapMatchings_injective_fixed_sizes {k : ℕ} (sizes : Fin (2 * k) → ℕ) :
    Function.Injective (fun p : Matching k × (∀ i, Matching (sizes i)) =>
      insertGapMatchings p.1 p.2) := by
  rintro ⟨q, g⟩ ⟨q', g'⟩ h
  change insertGapMatchings q g = insertGapMatchings q' g' at h
  have hroot : Function.Injective (insertedRootLabel sizes) := by
    apply (insertionOrder sizes).symm.injective.comp
    intro i j h
    exact congrArg (fun x : InsertionEndpoints sizes => (ofLex x).1) h
  apply Prod.ext
  · apply Subtype.ext
    funext i
    apply hroot
    rw [← insertedRootLabel_partner q g i, h, insertedRootLabel_partner]
  · funext i
    apply Subtype.ext
    funext j
    have hg : StrictMono (insertedGapLabel sizes i) := fun _ _ h =>
      (insertionOrder sizes).symm.strictMono (Sigma.Lex.right _ _ (Fin.succ_lt_succ_iff.mpr h))
    apply hg.injective
    rw [← insertedGapLabel_partner q g i j, h, insertedGapLabel_partner]

private noncomputable def insertionProfile (p : Σ n, Matching n) : ℕ × (ℕ → ℕ) :=
  if h : 0 < p.1 then
    let a := firstChord p.2 h
    ((componentEndpoints a).card, fun i => Nat.card {v : Fin (2 * p.1) //
      ¬ componentEndpoint a v ∧ cutRank (componentEndpoints a) v = i + 1})
  else (0, fun _ => 0)

/-- Size and partner recovery give injectivity even across different layouts. -/
theorem insertGapMatchings_injective :
    Function.Injective (fun p :
      Σ k : ℕ, Σ sizes : Fin (2 * k) → ℕ,
        {q : Matching k // 0 < k ∧ (crossingGraph q).Connected} ×
          (∀ i, Matching (sizes i)) =>
      let k := p.1
      let sizes := p.2.1
      (⟨k + ∑ i, sizes i, insertGapMatchings p.2.2.1.val p.2.2.2⟩ : Σ n, Matching n)) := by
  rintro ⟨k, s, q, g⟩ ⟨l, t, r, f⟩ h
  change (⟨k + ∑ i, s i, insertGapMatchings q.val g⟩ : Σ n, Matching n) =
    ⟨l + ∑ i, t i, insertGapMatchings r.val f⟩ at h
  have hk : 0 < k + ∑ i, s i := by have := q.property.1; omega
  have hl : 0 < l + ∑ i, t i := by have := r.property.1; omega
  have he := congrArg insertionProfile h
  have hprof := insertion_size_invariants q.val g q.property.1 hk q.property.2
  have hprof' := insertion_size_invariants r.val f r.property.1 hl r.property.2
  simp only [insertionProfile, dif_pos hk, dif_pos hl] at he
  have hroot := congrArg Prod.fst he
  have hkl : k = l := by
    have h₁ := hprof.1
    have h₂ := hprof'.1
    dsimp only at hroot h₁ h₂
    omega
  subst l
  have hst : s = t := by
    funext i
    have hi := congrArg (fun p : ℕ × (ℕ → ℕ) => p.2 i.val) he
    have h₁ := hprof.2 i
    have h₂ := hprof'.2 i
    dsimp only at hi h₁ h₂
    omega
  subst t
  have hout : insertGapMatchings q.val g = insertGapMatchings r.val f :=
    eq_of_heq (Sigma.mk.inj_iff.mp h).2
  have hin := insertGapMatchings_injective_fixed_sizes s (a₁ := (q.val, g))
    (a₂ := (r.val, f)) hout
  have hq : q = r := Subtype.ext (congrArg Prod.fst hin)
  have hg : g = f := congrArg Prod.snd hin
  subst r
  subst f
  rfl

/-- Root-and-gap data with a prescribed total number of chords. -/
def RootGapData (n : ℕ) :=
  Σ k : ℕ, Σ s : Fin (2 * k) → ℕ,
    {q : Matching k // 0 < k ∧ (crossingGraph q).Connected ∧
      (crossingGraph q).CliqueFree 3} ×
      ((∀ i, {g : Matching (s i) // (crossingGraph g).CliqueFree 3}) ×
        PLift (n = k + ∑ i, s i))

/-- Transport to the prescribed number of labels, without changing their order. -/
theorem cliqueFree_castMatching {n l : ℕ} (h : l = n) (q : Matching l)
    (hq : (crossingGraph q).CliqueFree 3) :
    (crossingGraph (h ▸ q : Matching n)).CliqueFree 3 := by
  subst n
  exact hq

/-- The size-preserving counting bijection for nonempty diagrams. -/
noncomputable def rootGapEquiv (n : ℕ) (hn : 0 < n) :
    RootGapData n ≃ {m : Matching n // (crossingGraph m).CliqueFree 3} := by
  let assemble (p : RootGapData n) : {m : Matching n // (crossingGraph m).CliqueFree 3} :=
    ⟨p.2.2.2.2.down.symm ▸ insertGapMatchings p.2.2.1.val (fun i => (p.2.2.2.1 i).val),
      cliqueFree_castMatching p.2.2.2.2.down.symm _
        (insertGapMatchings_cliqueFree _ _ p.2.2.1.property.2.2
          (fun i => (p.2.2.2.1 i).property))⟩
  refine Equiv.ofBijective assemble ⟨?_, ?_⟩
  · rintro ⟨k, s, q, g, ⟨ht⟩⟩ ⟨l, t, r, f, ⟨hu⟩⟩ h
    have hfcast {N L : ℕ} (e : L = N) (p : Matching L) :
        (⟨N, e ▸ p⟩ : Σ j, Matching j) = ⟨L, p⟩ := by
      subst N
      rfl
    have he := congrArg (fun x : {m : Matching n // (crossingGraph m).CliqueFree 3} =>
      (⟨n, x.val⟩ : Σ j, Matching j)) h
    change (⟨n, ht.symm ▸ insertGapMatchings q.val (fun i => (g i).val)⟩ : Σ j, Matching j) =
      ⟨n, hu.symm ▸ insertGapMatchings r.val (fun i => (f i).val)⟩ at he
    rw [hfcast, hfcast] at he
    let A := (⟨k, s, ⟨q.val, q.property.1, q.property.2.1⟩, fun i => (g i).val⟩ :
      Σ k : ℕ, Σ sizes : Fin (2 * k) → ℕ,
        {q : Matching k // 0 < k ∧ (crossingGraph q).Connected} × (∀ i, Matching (sizes i)))
    let B : Σ k : ℕ, Σ sizes : Fin (2 * k) → ℕ,
        {q : Matching k // 0 < k ∧ (crossingGraph q).Connected} × (∀ i, Matching (sizes i)) :=
      ⟨l, t, ⟨r.val, r.property.1, r.property.2.1⟩, fun i => (f i).val⟩
    have hab := insertGapMatchings_injective (a₁ := A) (a₂ := B) he
    have hkl : k = l := congrArg Sigma.fst hab
    subst l
    have hsigma : A.2 = B.2 := eq_of_heq (Sigma.mk.inj_iff.mp hab).2
    have hst : s = t := congrArg Sigma.fst hsigma
    subst t
    have hparts : A.2.2 = B.2.2 := eq_of_heq (Sigma.mk.inj_iff.mp hsigma).2
    have hq : q = r := Subtype.ext (congrArg (fun p => p.1.val) hparts)
    have hg : g = f := funext fun i => Subtype.ext (congrArg (fun p => p.2 i) hparts)
    subst r
    subst f
    rfl
  · rintro ⟨m, hm⟩
    obtain ⟨k, s, q, g, ht, hc, hq, hg, hp⟩ := exists_root_gap_insertion m hn hm
    have hk : 0 < k := by
      let := hc.nonempty
      let a : Chord q := Classical.choice inferInstance
      have := a.val.isLt
      omega
    refine ⟨⟨k, s, ⟨q, hk, hc, hq⟩, (fun i => ⟨g i, hg i⟩), ⟨ht⟩⟩, ?_⟩
    subst n
    apply Subtype.ext
    change insertGapMatchings q g = m
    exact Subtype.ext (funext fun j => (hp j).symm)

noncomputable def allThreeNoncrossing (n : ℕ) : ℕ :=
  Nat.card {m : Matching n // (crossingGraph m).CliqueFree 3}

/-- The size equation bounds both the root size and each gap size by the
total, so the dependent sum can use finite indices throughout. -/
def boundedRootGapEquiv (n : ℕ) :
    RootGapData n ≃ (Σ k : Fin (n + 1), Σ s : Fin (2 * k.val) → Fin (n + 1),
      {q : Matching k.val // 0 < k.val ∧ (crossingGraph q).Connected ∧
        (crossingGraph q).CliqueFree 3} ×
      ((∀ i, {g : Matching (s i).val // (crossingGraph g).CliqueFree 3}) ×
        PLift (n = k.val + ∑ i, (s i).val))) where
  toFun := fun ⟨k, s, q, g, ⟨ht⟩⟩ =>
    ⟨⟨k, by omega⟩, fun i => ⟨s i, by
      have hi : s i ≤ ∑ j, s j :=
        Finset.single_le_sum (f := s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega⟩, q, g, ⟨ht⟩⟩
  invFun := fun ⟨k, s, q, g, ht⟩ => ⟨k.val, fun i => (s i).val, q, g, ht⟩
  left_inv := by rintro ⟨k, s, q, g, ht⟩; rfl
  right_inv := by rintro ⟨⟨k, hk⟩, s, q, g, ht⟩; rfl

/-- The coefficient count resulting from the root and gaps bijection. -/
theorem allThreeNoncrossing_count (n : ℕ) (hn : 0 < n) :
    allThreeNoncrossing n =
      ∑ k : Fin (n + 1), ∑ s : Fin (2 * k.val) → Fin (n + 1),
        if n = k.val + ∑ i, (s i).val then
          (if 0 < k.val then connectedMatchings k.val else 0) *
            ∏ i, allThreeNoncrossing (s i).val
        else 0 := by
  classical
  let (j : ℕ) : Finite (Matching j) := by
    unfold Matching
    infer_instance
  let (p : Prop) : Finite (PLift p) := Finite.of_injective
    (fun _ : PLift p => ()) (fun a b _ => Subsingleton.elim a b)
  rw [allThreeNoncrossing, ← Nat.card_congr (rootGapEquiv n hn),
    Nat.card_congr (boundedRootGapEquiv n), Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  rw [Nat.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  rw [Nat.card_prod, Nat.card_prod, Nat.card_pi]
  have hp : Nat.card (PLift (n = k.val + ∑ i, (s i).val)) =
      if n = k.val + ∑ i, (s i).val then 1 else 0 := by
    split_ifs with h
    · let : Unique (PLift (n = k.val + ∑ i, (s i).val)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
      exact Nat.card_unique
    · let : IsEmpty (PLift (n = k.val + ∑ i, (s i).val)) := ⟨fun x => h x.down⟩
      exact Nat.card_of_isEmpty
  have hq : Nat.card {q : Matching k.val // 0 < k.val ∧ (crossingGraph q).Connected ∧
      (crossingGraph q).CliqueFree 3} = if 0 < k.val then connectedMatchings k.val else 0 := by
    split_ifs with h
    · refine Nat.card_congr (Equiv.subtypeEquivRight fun q => ?_)
      simp [h, and_comm]
    · let : IsEmpty {q : Matching k.val // 0 < k.val ∧ (crossingGraph q).Connected ∧
          (crossingGraph q).CliqueFree 3} := ⟨fun q => h q.property.1⟩
      exact Nat.card_of_isEmpty
  rw [hp, hq]
  split_ifs <;> simp [allThreeNoncrossing]

/-- Distinct boundary-gap regions force the crossing graph to be connected. -/
theorem distinctGapRegions_connected {n : ℕ} (m : Matching n) (hn : 0 < n)
    (hgap : distinctGapRegions m) : (crossingGraph m).Connected := by
  classical
  let G := crossingGraph m
  let last : Fin (2 * n) := ⟨2 * n - 1, by omega⟩
  obtain ⟨base, hbase⟩ := chord_representative m last
  let : Nonempty (Chord m) := ⟨base⟩
  suffices all : ∀ c, G.Reachable base c by
    exact ⟨fun a b => (all a).symm.trans (all b)⟩
  intro c
  by_contra hbc
  have hcb : ¬ G.Reachable c base := fun h => hbc h.symm
  let E := (Finset.univ : Finset (Fin (2 * n))).filter fun v =>
    ∃ a : Chord m, G.Reachable c a ∧ (v = a.val ∨ v = m.val a.val)
  have emem (v : Fin (2 * n)) :
      v ∈ E ↔ ∃ a : Chord m, G.Reachable c a ∧ (v = a.val ∨ v = m.val a.val) := by
    simp [E]
  have ecs : c.val ∈ E := (emem _).mpr ⟨c, ⟨.nil⟩, Or.inl rfl⟩
  have ens : E.Nonempty := ⟨_, ecs⟩
  let lo := E.min' ens
  let hi := E.max' ens
  have hlo : lo ∈ E := Finset.min'_mem _ _
  have hhi : hi ∈ E := Finset.max'_mem _ _
  have low {v : Fin (2 * n)} (hv : v ∈ E) : lo ≤ v := Finset.min'_le _ _ hv
  have high {v : Fin (2 * n)} (hv : v ∈ E) : v ≤ hi := Finset.le_max' _ _ hv
  have hlast : last ∉ E := by
    intro he
    obtain ⟨a, ha, hav⟩ := (emem _).mp he
    by_cases hab : a = base
    · exact hcb (hab ▸ ha)
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := disjoint_endpoints hab
      rcases hav with hv | hv <;> rcases hbase with hb | hb
      · exact h₁ (hv.symm.trans hb)
      · exact h₂ (hv.symm.trans hb)
      · exact h₃ (hv.symm.trans hb)
      · exact h₄ (hv.symm.trans hb)
  have hhilast : hi < last := by
    have hne : hi ≠ last := fun h => hlast (h ▸ hhi)
    have hle : hi ≤ last := by
      change hi.val ≤ 2 * n - 1
      have := hi.isLt
      omega
    exact lt_of_le_of_ne hle hne
  let k : Fin (2 * n) := ⟨hi.val + 1, by
    change hi.val < 2 * n - 1 at hhilast
    omega⟩
  have hk : hi.val + 1 = k.val := rfl
  have hjk : lo < k := by
    have h := low hhi
    omega
  have inside (d : Chord m) :
      (lo ≤ d.val ∧ d.val < k) ↔ (lo ≤ m.val d.val ∧ m.val d.val < k) := by
    by_cases hd : G.Reachable c d
    · have hda := (emem d.val).mpr ⟨d, hd, Or.inl rfl⟩
      have hdb := (emem (m.val d.val)).mpr ⟨d, hd, Or.inr rfl⟩
      have h₁ := low hda
      have h₂ := high hda
      have h₃ := low hdb
      have h₄ := high hdb
      omega
    · obtain ⟨a, ha, hav⟩ := (emem _).mp hlo
      obtain ⟨b, hb, hbv⟩ := (emem _).mp hhi
      have hs := component_same_side hd ha hb
      have hla : inOpenChord d lo ↔ inOpenChord d a.val := by
        rcases hav with h | h
        · rw [h]
        · rw [h]
          exact (outside_chord_no_split hd ha).symm
      have hhb : inOpenChord d hi ↔ inOpenChord d b.val := by
        rcases hbv with h | h
        · rw [h]
        · rw [h]
          exact (outside_chord_no_split hd hb).symm
      have hsame := hla.trans (hs.trans hhb.symm)
      have ane : a ≠ d := fun h => hd (h ▸ ha)
      have bne : b ≠ d := fun h => hd (h ▸ hb)
      obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := disjoint_endpoints ane
      obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := disjoint_endpoints bne
      have horder := d.property
      have hlh := low hhi
      unfold inOpenChord at hsame
      rcases hav with h | h <;> rcases hbv with h' | h' <;> omega
  have he : (fun i : Chord m => onArc i lo) = (fun i : Chord m => onArc i k) := by
    funext i
    apply propext
    have h := inside i
    have hi' := i.property
    unfold onArc
    omega
  exact (ne_of_lt hjk) (hgap he)

theorem connected_iff_distinctGapRegions {n : ℕ} (m : Matching n) (hn : 0 < n) :
    (crossingGraph m).Connected ↔ distinctGapRegions m :=
  ⟨connected_distinctGapRegions m, distinctGapRegions_connected m hn⟩

/-- The matching interpretation is the exact second clause of the draft statement. -/
theorem squaregraphs_eq_connectedMatchings (n : ℕ) (hn : 1 ≤ n) :
    squaregraphs n = connectedMatchings n := by
  have hp : 0 < n := by omega
  unfold squaregraphs connectedMatchings
  rw [if_neg (ne_of_gt hp)]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun m =>
    and_congr_right fun _ => (connected_iff_distinctGapRegions m hp).symm

end OMA.S_oeis_a194091

namespace OMA.S_oeis_a194091

open PowerSeries
open scoped BigOperators

private def convolution (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private theorem coeff_mul_convolution (f g : PowerSeries ℤ) (n : ℕ) :
    coeff n (f * g) = convolution (fun i => coeff i f) (fun i => coeff i g) n := by
  rw [coeff_mul, convolution, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

private def catalanCount (n : ℕ) : ℤ :=
  let c (k : ℕ) : ℤ := (k.centralBinom / (k + 1) : ℕ)
  c n * c (n + 2) - c (n + 1) ^ 2

private def squareTable : List ℤ :=
  [1, 2, 7, 34, 205, 1440, 11326, 97150, 892270, 8659616, 87941532, 927573164, 10103016689, 113114694644, 1297057177186, 15187072860290, 181131549586078, 2195973512911696, 27016037175039304]

-- Row k gives coefficients through degree 18 - k of (T²)^k.
private def powerTable : List (List ℤ) :=
  [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
   [1, 2, 7, 34, 205, 1440, 11326, 97150, 892270, 8659616, 87941532, 927573164, 10103016689, 113114694644, 1297057177186, 15187072860290, 181131549586078, 2195973512911696],
   [1, 4, 18, 96, 595, 4176, 32438, 273704, 2471649, 23608980, 236336768, 2461271820, 26510262346, 293928326476, 3341735886486, 38836087581224, 460146398609086],
   [1, 6, 33, 194, 1254, 8910, 68995, 576096, 5133060, 48348670, 477531663, 4912036248, 52322262382, 574407599148, 6473726328678, 74656332273012],
   [1, 8, 52, 336, 2282, 16568, 128920, 1071488, 9456515, 88042032, 859116104, 8734347608, 92031209022, 1000415916048, 11175519553696],
   [1, 10, 75, 530, 3795, 28332, 222960, 1854410, 16275315, 150176390, 1450217717, 14586249030, 152100756250, 1637420324640],
   [1, 12, 102, 784, 5925, 45672, 365310, 3054744, 26762538, 245432736, 2349982134, 23411431620, 241765388683],
   [1, 14, 133, 1106, 8820, 70378, 574301, 4847180, 42538951, 388812060, 3698843512, 36550207134],
   [1, 16, 168, 1504, 12644, 104592, 873152, 7462272, 65805738, 601073648, 5693311720],
   [1, 18, 207, 1986, 17577, 150840, 1290786, 11199222, 99505692, 910548356],
   [1, 20, 250, 2560, 23815, 212064, 1862710, 16440520, 147516775],
   [1, 22, 297, 3234, 31570, 291654, 2631959, 23668568],
   [1, 24, 348, 4016, 41070, 393480, 3650104],
   [1, 26, 403, 4914, 52559, 521924],
   [1, 28, 462, 5936, 66297],
   [1, 30, 525, 7090],
   [1, 32, 592],
   [1, 34],
   [1]]

private def powers (k n : ℕ) : ℤ := (powerTable.getD k []).getD n 0

private def countTable : List ℤ :=
  [0, 1, 1, 3, 14, 82, 554, 4132, 33154, 281459, 2499523, 23031395, 218862682, 2134993642, 21301755122, 216752986922, 2243977451994, 23590001630055, 251411579942151]

private def counts (n : ℕ) : ℤ := countTable.getD n 0

private theorem squareTable_check :
    ∀ n : Fin 19, squareTable.getD n.val 0 = convolution catalanCount catalanCount n.val := by
  decide

private theorem powers_step_check :
    ∀ k n : Fin 19, k.val + 1 + n.val ≤ 18 →
      powers (k.val + 1) n.val = convolution (powers k.val) (fun i => squareTable.getD i 0) n.val := by
  decide

private theorem powers_zero_check :
    ∀ n : Fin 19, powers 0 n.val = (if n.val = 0 then 1 else 0) := by
  decide

private theorem counts_check :
    ∀ n : Fin 19,
      counts n.val = catalanCount n.val - (if n.val = 0 then 1 else 0) -
        ∑ k ∈ Finset.range n.val, counts k * powers k (n.val - k) := by
  decide

private theorem coeff_T (n : ℕ) : coeff n T = catalanCount n := by
  simp only [T, coeff_mk, catalanCount, catalan_eq_centralBinom_div]

private theorem coeff_T_sq (n : ℕ) (hn : n ≤ 18) :
    coeff n (T ^ 2) = squareTable.getD n 0 := by
  rw [pow_two, coeff_mul_convolution]
  simp_rw [coeff_T]
  exact (squareTable_check ⟨n, by omega⟩).symm

private theorem coeff_powers (k n : ℕ) (h : k + n ≤ 18) :
    coeff n ((T ^ 2) ^ k) = powers k n := by
  induction k generalizing n with
  | zero =>
    rw [pow_zero, coeff_one]
    exact (powers_zero_check ⟨n, by omega⟩).symm
  | succ k ih =>
    rw [pow_succ, coeff_mul_convolution, powers_step_check ⟨k, by omega⟩ ⟨n, by omega⟩ h]
    apply Finset.sum_congr rfl
    intro i hi
    have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    change coeff i ((T ^ 2) ^ k) * coeff (n - i) (T ^ 2) =
      powers k i * squareTable.getD (n - i) 0
    rw [ih i (by omega), coeff_T_sq (n - i) (by omega)]

private theorem count_eq (he : A.subst (X * T ^ 2) = T - 1) (n : ℕ) (hn : n ≤ 18) :
    (squaregraphs n : ℤ) = counts n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [squaregraphs_coeff_recurrence he, map_sub, coeff_T, coeff_one,
      counts_check ⟨n, by omega⟩]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    have hkn := Finset.mem_range.mp hk
    rw [ih k hkn (by omega), coeff_powers k (n - k) (by omega)]

/-- The generating series clause implies all eight explicitly conjectured terms. -/
theorem squaregraphs_next_terms_of_series (he : A.subst (X * T ^ 2) = T - 1) :
    List.ofFn (fun i : Fin 8 => squaregraphs (11 + i.val)) =
      [23031395, 218862682, 2134993642, 21301755122, 216752986922,
        2243977451994, 23590001630055, 251411579942151] := by
  let values : Fin 8 → ℕ := fun i => (counts (11 + i.val)).toNat
  have h : (fun i : Fin 8 => squaregraphs (11 + i.val)) = values := by
    funext i
    have hi := i.isLt
    have hc := count_eq he (11 + i.val) (by omega)
    exact congrArg Int.toNat hc
  rw [h]
  decide


/-- For the local A194091 statement it suffices to prove the generating series identity. -/
theorem a194091_iff_series :
    (List.ofFn (fun i : Fin 8 => squaregraphs (11 + i.val)) =
      [23031395, 218862682, 2134993642, 21301755122, 216752986922,
        2243977451994, 23590001630055, 251411579942151] ∧
      (∀ n : ℕ, 1 ≤ n → squaregraphs n = connectedMatchings n) ∧
      A.subst (X * T ^ 2) = T - 1) ↔
      A.subst (X * T ^ 2) = T - 1 :=
  ⟨fun h => h.2.2, fun h =>
    ⟨squaregraphs_next_terms_of_series h, squaregraphs_eq_connectedMatchings, h⟩⟩


end OMA.S_oeis_a194091

namespace OMA.S_oeis_a194091

open PowerSeries
open scoped BigOperators

/-- In increasing order of left endpoints, a clique of three chords has the
standard six-endpoint order of a 3-crossing. -/
theorem crossingTriple_iff {n : ℕ} {m : Matching n} {i j k : Chord m}
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    ((crossingGraph m).Adj i j ∧ (crossingGraph m).Adj i k ∧ (crossingGraph m).Adj j k) ↔
      (k.val < m.val i.val ∧ m.val i.val < m.val j.val ∧ m.val j.val < m.val k.val) := by
  have hik := lt_trans hij hjk
  simp only [crossingGraph, hij, hjk, hik, true_and, not_lt_of_ge hij.le,
    not_lt_of_ge hjk.le, not_lt_of_ge hik.le, false_and, or_false]
  constructor
  · rintro ⟨⟨_, h₁⟩, ⟨h₂, _⟩, ⟨_, h₃⟩⟩
    exact ⟨h₂, h₁, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨⟨hjk.trans h₁, h₂⟩, ⟨h₁, h₂.trans h₃⟩, ⟨h₁.trans h₂, h₃⟩⟩


/-- The generating series that counts all 3-noncrossing matchings. -/
noncomputable def matchingSeries : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (allThreeNoncrossing n : ℤ))

private theorem allThreeNoncrossing_zero : allThreeNoncrossing 0 = 1 := by
  classical
  let : Subsingleton (Matching 0) := ⟨fun a b => Subtype.ext (funext fun x => x.elim0)⟩
  let m : Matching 0 := ⟨Fin.elim0, fun x => x.elim0, fun x => x.elim0⟩
  have hc : (crossingGraph m).CliqueFree 3 := by
    let : IsEmpty (Chord m) := ⟨fun a => a.val.elim0⟩
    let : Fintype (Chord m) := Fintype.ofIsEmpty
    have hz : Fintype.card (Chord m) = 0 := Fintype.card_eq_zero
    exact SimpleGraph.cliqueFree_of_card_lt (by omega)
  let : Subsingleton {m : Matching 0 // (crossingGraph m).CliqueFree 3} := inferInstance
  let : Nonempty {m : Matching 0 // (crossingGraph m).CliqueFree 3} := ⟨⟨m, hc⟩⟩
  exact Nat.card_unique

private theorem coeff_A_connected (k : ℕ) :
    coeff k A = if 0 < k then (connectedMatchings k : ℤ) else 0 := by
  rw [A, coeff_mk]
  by_cases h : 0 < k
  · rw [if_pos h, squaregraphs_eq_connectedMatchings k h]
  · have hk : k = 0 := by omega
    subst k
    simp [squaregraphs]

/-- The root decomposition gives the series identity for the actual counting
series, independently of any closed coefficient formula. -/
theorem matchingSeries_root_identity :
    A.subst (X * matchingSeries ^ 2) = matchingSeries - 1 := by
  ext n
  rw [MathToolbox.coeff_subst_X_mul, map_sub, coeff_one]
  cases n with
  | zero =>
    simp [coeff_A_connected, matchingSeries, allThreeNoncrossing_zero]
  | succ n =>
    let N := n + 1
    change (∑ k ∈ Finset.range (N + 1),
      coeff k A * coeff (N - k) ((matchingSeries ^ 2) ^ k)) =
      coeff N matchingSeries - (if N = 0 then 1 else 0)
    have hN : 0 < N := Nat.succ_pos n
    rw [if_neg (Nat.ne_of_gt hN), sub_zero]
    have hc := congrArg (fun x : ℕ => (x : ℤ)) (allThreeNoncrossing_count N hN)
    push_cast at hc
    rw [matchingSeries, coeff_mk, hc, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_A_connected, ← pow_mul, MathToolbox.coeff_pow_bounded _ _ _ N (Nat.sub_le _ _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hle : k.val ≤ N := Nat.le_of_lt_succ k.isLt
    have he : (∑ i, (s i).val) = N - k.val ↔ N = k.val + ∑ i, (s i).val := by omega
    by_cases h : N = k.val + ∑ i, (s i).val
    · simp only [if_pos h, if_pos (he.mpr h), coeff_mk]
    · simp only [if_neg h, if_neg (fun hs => h (he.mp hs)), mul_zero]


/-- The only remaining input to the stated identity is the enumeration of
all 3-noncrossing matchings by the Catalan determinant. -/
theorem a194091_series_of_total_count
    (h : ∀ n : ℕ, (allThreeNoncrossing n : ℤ) =
      (catalan n : ℤ) * catalan (n + 2) - (catalan (n + 1) : ℤ)^2) :
    A.subst (X * T ^ 2) = T - 1 := by
  have he : matchingSeries = T := by
    ext n
    simpa only [matchingSeries, T, coeff_mk] using h n
  rw [← he]
  exact matchingSeries_root_identity


/-- Once the matching-to-walk count is established, the octant kernel supplies
the Catalan series and hence the A194091 generating function. -/
theorem a194091_series_of_octant_count
    (h : ∀ n : ℕ, (allThreeNoncrossing n : ℤ) =
      MathToolbox.Octant.killed (MathToolbox.Octant.delta 2 1) (2 * n) 2 1) :
    A.subst (X * T ^ 2) = T - 1 :=
  a194091_series_of_total_count fun n => (h n).trans (MathToolbox.Octant.octant_return_catalan n)


/-- All three clauses reduce to the single matching-to-octant count. -/
theorem a194091_of_octant_count
    (h : ∀ n : ℕ, (allThreeNoncrossing n : ℤ) =
      MathToolbox.Octant.killed (MathToolbox.Octant.delta 2 1) (2 * n) 2 1) :
    List.ofFn (fun i : Fin 8 => squaregraphs (11 + i.val)) =
      [23031395, 218862682, 2134993642, 21301755122, 216752986922,
        2243977451994, 23590001630055, 251411579942151] ∧
    (∀ n : ℕ, 1 ≤ n → squaregraphs n = connectedMatchings n) ∧
    A.subst (X * T ^ 2) = T - 1 :=
  a194091_iff_series.mpr (a194091_series_of_octant_count h)


/-- The remaining combinatorial input can be given as an equivalence of finite
types, with no separate hypothesis about the recurrence or its coefficients. -/
theorem a194091_of_walk_equiv
    (e : ∀ n : ℕ, {m : Matching n // (crossingGraph m).CliqueFree 3} ≃
      MathToolbox.Octant.Walk 2 1 (2 * n) 2 1) :
    List.ofFn (fun i : Fin 8 => squaregraphs (11 + i.val)) =
      [23031395, 218862682, 2134993642, 21301755122, 216752986922,
        2243977451994, 23590001630055, 251411579942151] ∧
    (∀ n : ℕ, 1 ≤ n → squaregraphs n = connectedMatchings n) ∧
    A.subst (X * T ^ 2) = T - 1 := by
  apply a194091_of_octant_count
  intro n
  rw [allThreeNoncrossing, Nat.card_congr (e n), MathToolbox.Octant.card_walk]


end OMA.S_oeis_a194091

namespace OMA.S_oeis_a194091

open scoped List
open MathToolbox.Knuth
open MathToolbox.RowInsertion

/-- The already processed right endpoints whose partners have not yet
been processed at the cut (c). -/
def activeRights {n : ℕ} (m : Matching n) (c : ℕ) : List (Fin (2 * n)) :=
  ((Finset.univ : Finset (Fin (2 * n))).filter
    (fun r => (m.val r).val < c ∧ c ≤ r.val)).sort (· ≥ ·)

/-- Left endpoints of active chords, in decreasing order of right endpoint. -/
def activeWord {n : ℕ} (m : Matching n) (c : ℕ) : List ℕ :=
  (activeRights m c).map (fun r => (m.val r).val)

theorem mem_activeRights {n : ℕ} {m : Matching n} {c : ℕ} {r : Fin (2 * n)} :
    r ∈ activeRights m c ↔ (m.val r).val < c ∧ c ≤ r.val := by
  simp [activeRights, Finset.mem_sort]

theorem activeRights_order {n : ℕ} (m : Matching n) (c : ℕ) :
    (activeRights m c).Pairwise (· > ·) := by
  exact Finset.sortedGT_sort _ |>.pairwise

theorem activeWord_nodup {n : ℕ} (m : Matching n) (c : ℕ) :
    (activeWord m c).Nodup := by
  apply (activeRights_order m c).nodup.map
  exact fun _ _ h => m.property.1.injective (Fin.ext h)

private theorem triple_sublist_of_active {n : ℕ} {m : Matching n} {c : ℕ}
    {r s t : Fin (2 * n)} (hr : r ∈ activeRights m c) (hs : s ∈ activeRights m c)
    (ht : t ∈ activeRights m c) (hrs : s < r) (hst : t < s) :
    [r,s,t] <+ activeRights m c := by
  have hstrict : [r,s,t].Pairwise (· > ·) := by
    simp [List.pairwise_cons, hrs, hst, hst.trans hrs]
  have hsub : [r,s,t] <+~ activeRights m c := by
    apply List.subperm_of_subset hstrict.nodup
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact hr
    · exact hs
    · exact ht
  exact List.sublist_of_subperm_of_pairwise hsub (hstrict.imp fun h => h.le)
    ((activeRights_order m c).imp fun h => h.le)

/-- A descending triple of active left labels is exactly three active chords
whose right and left endpoints are ordered in the same way. -/
theorem activeWord_three_iff {n : ℕ} (m : Matching n) (c : ℕ) :
    HasDecreasing 3 (activeWord m c) ↔
      ∃ r s t : Fin (2 * n), r ∈ activeRights m c ∧ s ∈ activeRights m c ∧
        t ∈ activeRights m c ∧ t < s ∧ s < r ∧ m.val t < m.val s ∧ m.val s < m.val r := by
  constructor
  · rintro ⟨w, hw, hd, hlen⟩
    obtain ⟨z, hz, rfl⟩ := List.sublist_map_iff.mp hw
    have hn : z.length = 3 := by simpa using hlen
    obtain ⟨r,s,t,rfl⟩ : ∃ r s t, z = [r,s,t] := by
      match z with
      | a :: b :: d :: tail =>
        have : tail = [] := List.length_eq_zero_iff.mp (by simpa using hn)
        exact ⟨a,b,d,by rw [this]⟩
      | [] | [_] | [_,_] => simp at hn
    have hr := (activeRights_order m c).sublist hz
    have hsr := (List.pairwise_cons.mp hr).1 s (by simp)
    have hts := (List.pairwise_cons.mp (List.pairwise_cons.mp hr).2).1 t (by simp)
    have hms := (List.pairwise_cons.mp hd).1 (m.val s).val (by simp)
    have hmt := (List.pairwise_cons.mp (List.pairwise_cons.mp hd).2).1 (m.val t).val (by simp)
    exact ⟨r,s,t,hz.subset (by simp),hz.subset (by simp),hz.subset (by simp),hts,hsr,hmt,hms⟩
  · rintro ⟨r,s,t,hr,hs,ht,hts,hsr,hmt,hms⟩
    refine ⟨[(m.val r).val,(m.val s).val,(m.val t).val], ?_, ?_, rfl⟩
    · exact (triple_sublist_of_active hr hs ht hsr hts).map (fun x => (m.val x).val)
    · have h₁ : (m.val t).val < (m.val s).val := hmt
      have h₂ : (m.val s).val < (m.val r).val := hms
      simp [List.pairwise_cons, h₁, h₂, h₁.trans h₂]

private theorem ordered_triangle {n : ℕ} {m : Matching n}
    (h : ¬(crossingGraph m).CliqueFree 3) :
    ∃ i j k : Chord m, i.val < j.val ∧ j.val < k.val ∧
      (crossingGraph m).Adj i j ∧ (crossingGraph m).Adj i k ∧ (crossingGraph m).Adj j k := by
  classical
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨s, hs⟩ := h
  obtain ⟨a,b,c,hab,hac,hbc,_⟩ := SimpleGraph.is3Clique_iff.mp hs
  have ab : a.val ≠ b.val := fun hm => hab.ne (Subtype.ext hm)
  have ac : a.val ≠ c.val := fun hm => hac.ne (Subtype.ext hm)
  have bc : b.val ≠ c.val := fun hm => hbc.ne (Subtype.ext hm)
  rcases lt_or_gt_of_ne ab with hab' | hba'
  · rcases lt_or_gt_of_ne bc with hbc' | hcb'
    · exact ⟨a,b,c,hab',hbc',hab,hac,hbc⟩
    · rcases lt_or_gt_of_ne ac with hac' | hca'
      · exact ⟨a,c,b,hac',hcb',hac,hab,hbc.symm⟩
      · exact ⟨c,a,b,hca',hab',hac.symm,hbc.symm,hab⟩
  · rcases lt_or_gt_of_ne ac with hac' | hca'
    · exact ⟨b,a,c,hba',hac',hab.symm,hbc,hac⟩
    · rcases lt_or_gt_of_ne bc with hbc' | hcb'
      · exact ⟨b,c,a,hbc',hca',hbc,hab.symm,hac.symm⟩
      · exact ⟨c,b,a,hcb',hba',hbc.symm,hac.symm,hab.symm⟩

/-- A matching is 3-noncrossing exactly when no cut word has a decreasing
triple. The cut after the largest of three left endpoints witnesses the
reverse implication. -/
theorem cliqueFree_iff_no_active_triple {n : ℕ} (m : Matching n) :
    (crossingGraph m).CliqueFree 3 ↔ ∀ c, ¬HasDecreasing 3 (activeWord m c) := by
  classical
  constructor
  · intro h c hw
    obtain ⟨r,s,t,hr,hs,ht,hts,hsr,hmt,hms⟩ := (activeWord_three_iff m c).mp hw
    rw [mem_activeRights] at hr hs ht
    let i : Chord m := ⟨m.val t, by rw [m.property.1 t]; exact Nat.lt_of_lt_of_le ht.1 ht.2⟩
    let j : Chord m := ⟨m.val s, by rw [m.property.1 s]; exact Nat.lt_of_lt_of_le hs.1 hs.2⟩
    let k : Chord m := ⟨m.val r, by rw [m.property.1 r]; exact Nat.lt_of_lt_of_le hr.1 hr.2⟩
    apply h {i,j,k}
    apply SimpleGraph.is3Clique_triple_iff.mpr
    apply (crossingTriple_iff hmt hms).mpr
    change m.val r < m.val (m.val t) ∧ m.val (m.val t) < m.val (m.val s) ∧
      m.val (m.val s) < m.val (m.val r)
    rw [m.property.1 t, m.property.1 s, m.property.1 r]
    exact ⟨Nat.lt_of_lt_of_le hr.1 ht.2, hts, hsr⟩
  · intro h
    by_contra hn
    obtain ⟨i,j,k,hij,hjk,hij',hik',hjk'⟩ := ordered_triangle hn
    obtain ⟨hl,h₁,h₂⟩ := (crossingTriple_iff hij hjk).mp ⟨hij',hik',hjk'⟩
    let c := k.val.val + 1
    have hijN : i.val.val < j.val.val := hij
    have hjkN : j.val.val < k.val.val := hjk
    apply h c
    apply (activeWord_three_iff m c).mpr
    refine ⟨m.val k.val,m.val j.val,m.val i.val,?_,?_,?_,h₁,h₂,?_,?_⟩
    · rw [mem_activeRights, m.property.1 k.val]
      exact ⟨Nat.lt_succ_self _, (Nat.succ_le_of_lt hl).trans (h₁.trans h₂).le⟩
    · rw [mem_activeRights, m.property.1 j.val]
      exact ⟨hjkN.trans (Nat.lt_succ_self _), (Nat.succ_le_of_lt hl).trans h₁.le⟩
    · rw [mem_activeRights, m.property.1 i.val]
      exact ⟨(hijN.trans hjkN).trans (Nat.lt_succ_self _), Nat.succ_le_of_lt hl⟩
    · simpa only [m.property.1 i.val, m.property.1 j.val] using hij
    · simpa only [m.property.1 j.val, m.property.1 k.val] using hjk

/-- Crossing a right endpoint from right to left opens exactly its chord.
It comes last in the active word because its right endpoint is smallest. -/
theorem activeWord_open {n : ℕ} (m : Matching n) (j : Fin (2 * n))
    (hj : m.val j < j) :
    activeWord m j.val = activeWord m (j.val + 1) ++ [(m.val j).val] := by
  have hRights : activeRights m j.val = activeRights m (j.val + 1) ++ [j] := by
    apply List.Pairwise.eq_of_mem_iff (activeRights_order m j.val)
    · apply List.pairwise_append.mpr
      refine ⟨activeRights_order m (j.val + 1), by simp, ?_⟩
      intro r hr t ht
      have he : t = j := by simpa using ht
      subst t
      exact (mem_activeRights.mp hr).2
        |> fun h => Nat.lt_of_succ_le h
    · intro r
      simp only [mem_activeRights, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hleft, hright⟩
        by_cases he : r = j
        · exact Or.inr he
        · have hv : r.val ≠ j.val := fun he' => he (Fin.ext he')
          exact Or.inl ⟨by omega, by omega⟩
      · rintro (⟨hl, hr⟩ | rfl)
        · refine ⟨?_, by omega⟩
          by_contra! h
          have he : (m.val r).val = j.val := by omega
          have he' : r = m.val j := (m.property.1 r).symm.trans (congrArg m.val (Fin.ext he))
          have heval := congrArg Fin.val he'
          change (m.val j).val < j.val at hj
          omega
        · exact ⟨hj, le_rfl⟩
  simp [activeWord, hRights]

/-- Crossing a left endpoint from right to left closes that chord. Its
label is the current maximum, so a strict cutoff deletes it. -/
theorem activeWord_close {n : ℕ} (m : Matching n) (j : Fin (2 * n))
    (hj : j < m.val j) :
    activeWord m j.val = (activeWord m (j.val + 1)).filter (· < j.val) := by
  have hRights : activeRights m j.val =
      (activeRights m (j.val + 1)).filter (fun r => (m.val r).val < j.val) := by
    apply List.Pairwise.eq_of_mem_iff (activeRights_order m j.val)
    · exact (activeRights_order m (j.val + 1)).sublist List.filter_sublist
    · intro r
      simp only [mem_activeRights, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hl, hr⟩
        have hne : r.val ≠ j.val := by
          intro he
          have he' : r = j := Fin.ext he
          subst r
          exact (not_lt_of_ge hj.le) hl
        exact ⟨⟨by omega, by omega⟩, hl⟩
      · rintro ⟨⟨_, hr⟩, hl⟩
        exact ⟨hl, by omega⟩
  rw [activeWord, activeWord, List.filter_map, hRights]
  rfl

theorem activeWord_initial {n : ℕ} (m : Matching n) : activeWord m (2 * n) = [] := by
  have he : activeRights m (2 * n) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    exact (Nat.not_le_of_lt r.isLt) (mem_activeRights.mp hr).2
  simp [activeWord, he]

theorem activeWord_final {n : ℕ} (m : Matching n) : activeWord m 0 = [] := by
  have he : activeRights m 0 = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    exact Nat.not_lt_zero _ (mem_activeRights.mp hr).1
  simp [activeWord, he]

/-- Every active left endpoint lies strictly below the cut. -/
theorem activeWord_bound {n : ℕ} {m : Matching n} {c x : ℕ}
    (h : x ∈ activeWord m c) : x < c := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h
  exact (mem_activeRights.mp hr).1

/-- A right endpoint of a 3-noncrossing matching admits a successful
two-row insertion, and its result is a trace at the new cut. -/
theorem activeWord_open_trace {n : ℕ} (m : Matching n) (j : Fin (2 * n))
    (hj : m.val j < j) (hf : (crossingGraph m).CliqueFree 3)
    {a b : List ℕ} (hc : Columns a b) (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·))
    (ht : CutTrace (activeWord m (j.val + 1)) [a,b]) :
    ∃ u v i, pushWithIndex (m.val j).val [a,b] = some ([u,v],i) ∧
      CutTrace (activeWord m j.val) [u,v] ∧ Columns u v ∧
      u.Pairwise (· < ·) ∧ v.Pairwise (· < ·) := by
  let x := (m.val j).val
  have hs : ∀ r ∈ [a,b], r.Pairwise (· < ·) := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ha
    · exact hb
  have hnodup := (ht.labels.nodup_iff).mp (activeWord_nodup m (j.val + 1))
  have hx : x ∉ activeWord m (j.val + 1) := by
    intro hx'
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hx'
    have he' : r = j := m.property.1.injective (Fin.ext he)
    subst r
    exact Nat.not_succ_le_self _ (mem_activeRights.mp hr).2
  have hn : (x :: (a ++ b)).Nodup := by
    apply List.nodup_cons.mpr
    simpa using And.intro (fun hh => hx (ht.labels.mem_iff.mpr hh)) hnodup
  have hover : ¬(push (some x) [a,b]).2.isSome := by
    rw [cut_overflow_iff x ht.reading hc ha hb hn, ← activeWord_open m j hj]
    exact (cliqueFree_iff_no_active_triple m).mp hf j.val
  obtain ⟨u,v,i,hi⟩ : ∃ u v i, pushWithIndex x [a,b] = some ([u,v],i) := by
    rcases h₁ : bump x a with ⟨a', c⟩
    cases c with
    | none => exact ⟨a',b,0,by simp [pushWithIndex, h₁]⟩
    | some y =>
      rcases h₂ : bump y b with ⟨b', d⟩
      cases d with
      | none => exact ⟨a',b',1,by simp [pushWithIndex, h₁, h₂]⟩
      | some z => simp [push, h₁, h₂] at hover
  have hnd : ((some x).toList ++ [a,b].flatten).Nodup := by simpa using hn
  have hstrict := push_strict (some x) [a,b] hs hnd
  rw [push_of_pushWithIndex hi] at hstrict
  have hcol := pushWithIndex_columnOrdered (show ColumnOrdered [a,b] from ⟨hc, trivial⟩) hi
  refine ⟨u,v,i,hi,?_,hcol.1,hstrict u (by simp),hstrict v (by simp)⟩
  rw [activeWord_open m j hj]
  exact CutTrace.insert ht hs (by simpa using hnd) hi

/-- At a left endpoint the cutoff really removes the maximum active label.
It deletes exactly one legal corner of the tableau. -/
theorem activeWord_close_trace {n : ℕ} (m : Matching n) (j : Fin (2 * n))
    (hj : j < m.val j) {rows : List (List ℕ)} (hc : ColumnOrdered rows)
    (hs : ∀ r ∈ rows, r.Pairwise (· < ·))
    (ht : CutTrace (activeWord m (j.val + 1)) rows) :
    CutTrace (activeWord m j.val) (rows.map (fun r => r.filter (· < j.val))) ∧
      ∃ i, CornerAt i rows ∧ rows.map List.length =
        growRow i ((rows.map (fun r => r.filter (· < j.val))).map List.length) := by
  have hm : j.val ∈ activeWord m (j.val + 1) := by
    apply List.mem_map.mpr
    refine ⟨m.val j, ?_, congrArg Fin.val (m.property.1 j)⟩
    rw [mem_activeRights, m.property.1 j]
    exact ⟨Nat.lt_succ_self _, hj⟩
  have hn := ht.labels.nodup_iff.mp (activeWord_nodup m (j.val + 1))
  have hbound : ∀ x ∈ rows.flatten, x ≤ j.val := by
    intro x hx
    exact Nat.le_of_lt_succ (activeWord_bound (ht.labels.mem_iff.mpr hx))
  refine ⟨?_, max_filter_corner rows j.val hc hs hn (ht.labels.mem_iff.mp hm) hbound⟩
  rw [activeWord_close m j hj]
  exact CutTrace.restrict j.val ht

theorem columns_filterLT {a b : List ℕ} (hc : Columns a b) (k : ℕ)
    (hb : b.Pairwise (· < ·)) : Columns (a.filter (· < k)) (b.filter (· < k)) := by
  induction hc with
  | nil a => exact Columns.nil _
  | @cons a b a' b' hab hc ih =>
    obtain ⟨hb', htail⟩ := List.pairwise_cons.mp hb
    by_cases h : b < k
    · simpa [h, hab.trans h] using Columns.cons hab (ih htail)
    · have hzero : (b' : List ℕ).filter (· < k) = [] := List.filter_eq_nil_iff.mpr fun c hm => by
        intro h'
        have hck : c < k := of_decide_eq_true h'
        exact h ((hb' c hm).trans hck)
      rw [show (b :: b').filter (· < k) = [] by simp [h, hzero]]
      exact Columns.nil _

/-- Any cut of a 3-noncrossing matching is reached from the empty tableau
using only legal two-row operations. -/
theorem activeWord_twoRow_trace {n : ℕ} (m : Matching n)
    (hf : (crossingGraph m).CliqueFree 3) (c : ℕ) (hb : c ≤ 2 * n) :
    ∃ a b, CutTrace (activeWord m c) [a,b] ∧ Columns a b ∧
      a.Pairwise (· < ·) ∧ b.Pairwise (· < ·) := by
  refine Nat.decreasingInduction' (n := 2 * n) (m := c) ?_ hb ?_
  · intro k hk _ ih
    obtain ⟨a,b,ht,hcol,ha,hb⟩ := ih
    let j : Fin (2 * n) := ⟨k,hk⟩
    rcases lt_or_gt_of_ne (m.property.2 j) with hopen | hclose
    · obtain ⟨u,v,_,_,ht',hc',hu,hv⟩ := activeWord_open_trace m j hopen hf hcol ha hb ht
      exact ⟨u,v,ht',hc',hu,hv⟩
    · have hs : ∀ r ∈ [a,b], r.Pairwise (· < ·) := by
        intro r hr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · exact ha
        · exact hb
      have h := activeWord_close_trace m j hclose (show ColumnOrdered [a,b] from ⟨hcol,trivial⟩) hs ht
      exact ⟨_,_,h.1,columns_filterLT hcol k hb,ha.sublist List.filter_sublist,
        hb.sublist List.filter_sublist⟩
  · rw [activeWord_initial]
    exact ⟨[],[],CutTrace.empty,Columns.nil _,by simp,by simp⟩


end OMA.S_oeis_a194091

namespace OMA.S_oeis_a194091

open MathToolbox.RowInsertion MathToolbox.Octant

/-- A two-row tableau together with its certified active word at the cut. -/
structure TableauAt {n : ℕ} (m : Matching n) (c : ℕ) where
  top : List ℕ
  bottom : List ℕ
  columns : Columns top bottom
  topOrder : top.Pairwise (· < ·)
  bottomOrder : bottom.Pairwise (· < ·)
  trace : CutTrace (activeWord m c) [top,bottom]

private theorem columns_length {a b : List ℕ} (h : Columns a b) : b.length ≤ a.length := by
  induction h with
  | nil => simp
  | cons _ _ ih => simpa only [List.length_cons] using Nat.succ_le_succ ih

def TableauAt.shape {n : ℕ} {m : Matching n} {c : ℕ} (t : TableauAt m c) : TwoRowShape :=
  ⟨(t.top.length,t.bottom.length), columns_length t.columns⟩

def emptyShape : TwoRowShape := ⟨(0,0), le_rfl⟩

def initialTableau {n : ℕ} (m : Matching n) : TableauAt m (2 * n) :=
  ⟨[],[],Columns.nil _,by simp,by simp,by rw [activeWord_initial]; exact CutTrace.empty⟩

theorem finalTableau_empty {n : ℕ} {m : Matching n} (t : TableauAt m 0) :
    t.top = [] ∧ t.bottom = [] := by
  have h := t.trace.labels
  rw [activeWord_final] at h
  have he := h.length_eq
  simp at he
  have ha : t.top.length = 0 := by omega
  have hb : t.bottom.length = 0 := by omega
  exact ⟨by simpa using ha, by simpa using hb⟩

private theorem grows_shapeStep {s t : TwoRowShape} {i : ℕ} (hi : i < 2)
    (h : [t.val.1,t.val.2] = growRow i [s.val.1,s.val.2]) : ShapeStep s t := by
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have h' : t.val.1 = s.val.1 + 1 ∧ t.val.2 = s.val.2 := by simpa [growRow] using h
    exact Or.inl h'
  · have h' : t.val.1 = s.val.1 ∧ t.val.2 = s.val.2 + 1 := by simpa [growRow] using h
    exact Or.inr (Or.inr (Or.inl h'))

theorem shapeStep_flip {s t : TwoRowShape} (h : ShapeStep s t) : ShapeStep t s := by
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inr (Or.inl ⟨h₁,h₂.symm⟩)
  · exact Or.inl ⟨h₁,h₂.symm⟩
  · exact Or.inr (Or.inr (Or.inr ⟨h₁.symm,h₂⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h₁.symm,h₂⟩))

/-- The recorded operation is tied to the actual endpoint of the matching,
not just to its shape. -/
def EndpointTableauStep {n : ℕ} {m : Matching n} (j : Fin (2 * n))
    (s : TableauAt m (j.val + 1)) (t : TableauAt m j.val) : Prop :=
  (m.val j < j ∧ ∃ i, pushWithIndex (m.val j).val [s.top,s.bottom] = some ([t.top,t.bottom],i)) ∨
  (j < m.val j ∧ t.top = s.top.filter (· < j.val) ∧ t.bottom = s.bottom.filter (· < j.val))

/-- A fixed tableau and endpoint determine the next tableau. -/
theorem EndpointTableauStep.unique {n : ℕ} {m : Matching n} {j : Fin (2 * n)}
    {s : TableauAt m (j.val + 1)} {t u : TableauAt m j.val}
    (ht : EndpointTableauStep j s t) (hu : EndpointTableauStep j s u) : t = u := by
  suffices h : t.top = u.top ∧ t.bottom = u.bottom by
    cases t
    cases u
    rcases h with ⟨h₁,h₂⟩
    cases h₁
    cases h₂
    rfl
  rcases ht with ⟨ht,i,hi⟩ | ⟨ht,hta,htb⟩
  · rcases hu with ⟨_,k,hk⟩ | ⟨hu,_,_⟩
    · have h := congrArg Prod.fst (Option.some.inj (hi.symm.trans hk))
      simpa using h
    · exact (ht.asymm hu).elim
  · rcases hu with ⟨hu,_,_⟩ | ⟨_,hua,hub⟩
    · exact (ht.asymm hu).elim
    · exact ⟨hta.trans hua.symm,htb.trans hub.symm⟩

theorem exists_endpointTableauStep {n : ℕ} {m : Matching n}
    (hf : (crossingGraph m).CliqueFree 3) (j : Fin (2 * n))
    (s : TableauAt m (j.val + 1)) :
    ∃ t : TableauAt m j.val, EndpointTableauStep j s t ∧ ShapeStep s.shape t.shape := by
  rcases lt_or_gt_of_ne (m.property.2 j) with hopen | hclose
  · obtain ⟨a,b,i,hi,ht,hc,ha,hb⟩ :=
      activeWord_open_trace m j hopen hf s.columns s.topOrder s.bottomOrder s.trace
    let t : TableauAt m j.val := ⟨a,b,hc,ha,hb,ht⟩
    have ⟨hindex, hgrow⟩ := pushWithIndex_shape hi
    exact ⟨t,Or.inl ⟨hopen,i,hi⟩,
      grows_shapeStep (by simpa using hindex) (by simpa [TableauAt.shape,t] using hgrow)⟩
  · have hsort : ∀ r ∈ [s.top,s.bottom], r.Pairwise (· < ·) := by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · exact s.topOrder
      · exact s.bottomOrder
    obtain ⟨ht,i,hi,hgrow⟩ := activeWord_close_trace m j hclose
      (show ColumnOrdered [s.top,s.bottom] from ⟨s.columns,trivial⟩) hsort s.trace
    let t : TableauAt m j.val :=
      ⟨_,_,columns_filterLT s.columns j.val s.bottomOrder,
        s.topOrder.sublist List.filter_sublist,s.bottomOrder.sublist List.filter_sublist,ht⟩
    have hindex : i < 2 := by
      rcases i with _ | (_ | i)
      · decide
      · decide
      · exfalso
        cases i <;> exact hi
    exact ⟨t,Or.inr ⟨hclose,rfl,rfl⟩,
      shapeStep_flip (grows_shapeStep hindex (by simpa [TableauAt.shape,t] using hgrow))⟩

/-- The scan retains an ordered history all the way back to its empty
initial state. Each constructor consumes exactly one endpoint. -/
inductive MatchingHistory {n : ℕ} (m : Matching n) :
    (c : ℕ) → TableauAt m c → Type
  | initial : MatchingHistory m (2 * n) (initialTableau m)
  | advance {j : Fin (2 * n)} {s : TableauAt m (j.val + 1)} {t : TableauAt m j.val} :
      MatchingHistory m (j.val + 1) s → EndpointTableauStep j s t →
      ShapeStep s.shape t.shape → MatchingHistory m j.val t

/-- The shapes of a history, most recently visited first. -/
noncomputable def MatchingHistory.shapes {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) : List TwoRowShape := by
  induction h with
  | initial => exact [emptyShape]
  | @advance j s t _ _ _ ih => exact t.shape :: ih

theorem MatchingHistory.shapes_head {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) : h.shapes = t.shape :: h.shapes.tail := by
  cases h <;> rfl

private theorem MatchingHistory.at_initial {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) (hc : c = 2 * n) :
    t.top = [] ∧ t.bottom = [] ∧ h.shapes = [emptyShape] := by
  cases h with
  | initial => exact ⟨rfl,rfl,rfl⟩
  | @advance j s t _ _ _ =>
    exact (j.isLt.ne hc).elim

theorem MatchingHistory.preceding {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) (hc : c < 2 * n) :
    ∃ s : TableauAt m (c + 1), ∃ p : MatchingHistory m (c + 1) s,
      EndpointTableauStep ⟨c,hc⟩ s t ∧ h.shapes = t.shape :: p.shapes := by
  cases h with
  | initial => exact (Nat.lt_irrefl _ hc).elim
  | @advance j s t p he _ => exact ⟨s,p,he,rfl⟩

/-- For a fixed matching, independently certified full scans have the
same tableau and the same ordered shapes at every cut. -/
theorem MatchingHistory.unique_shapes {n : ℕ} {m : Matching n} (c : ℕ) (hc : c ≤ 2 * n) :
    ∀ {t u : TableauAt m c}, (h : MatchingHistory m c t) → (g : MatchingHistory m c u) →
      t = u ∧ h.shapes = g.shapes := by
  refine Nat.decreasingInduction' (m := c) (n := 2 * n)
    (P := fun k => ∀ {a b : TableauAt m k}, (p : MatchingHistory m k a) →
      (q : MatchingHistory m k b) → a = b ∧ p.shapes = q.shapes) ?_ hc ?_
  · intro j hj _ ih t u h g
    obtain ⟨s,p,hp,hs⟩ := h.preceding hj
    obtain ⟨r,q,hq,hr⟩ := g.preceding hj
    obtain ⟨he,hseq⟩ := ih p q
    subst r
    have ht := EndpointTableauStep.unique hp hq
    exact ⟨ht,by rw [hs,hr,ht,hseq]⟩
  · intro t u h g
    obtain ⟨ht₁,ht₂,ht⟩ := h.at_initial rfl
    obtain ⟨hu₁,hu₂,hu⟩ := g.at_initial rfl
    refine ⟨?_,ht.trans hu.symm⟩
    have h₁ := ht₁.trans hu₁.symm
    have h₂ := ht₂.trans hu₂.symm
    cases t
    cases u
    cases h₁
    cases h₂
    rfl

/-- Each cut belongs to a single successive history from the top cut. -/
theorem matchingHistory_exists {n : ℕ} (m : Matching n) (hf : (crossingGraph m).CliqueFree 3)
    (c : ℕ) (hc : c ≤ 2 * n) :
    ∃ t : TableauAt m c, Nonempty (MatchingHistory m c t) := by
  refine Nat.decreasingInduction' (m := c) (n := 2 * n) ?_ hc ?_
  · intro k hk _ h
    obtain ⟨s,⟨hs⟩⟩ := h
    obtain ⟨t,ht,hshape⟩ := exists_endpointTableauStep hf ⟨k,hk⟩ s
    exact ⟨t,⟨MatchingHistory.advance hs ht hshape⟩⟩
  · exact ⟨initialTableau m,⟨MatchingHistory.initial⟩⟩

/-- Reindexing a walk by equal length and endpoint leaves its vertices intact. -/
def reindexWalk {a b : ℤ} {k l : ℕ} {x y u v : ℤ}
    (hl : k = l) (hx : x = u) (hy : y = v) (w : Walk a b k x y) : Walk a b l u v :=
  hl ▸ hx ▸ hy ▸ w

@[simp] theorem vertices_reindexWalk {a b : ℤ} {k l : ℕ} {x y u v : ℤ}
    (hl : k = l) (hx : x = u) (hy : y = v) (w : Walk a b k x y) :
    walkVertices a b l u v (reindexWalk hl hx hy w) = walkVertices a b k x y w := by
  subst l
  subst u
  subst v
  rfl

private noncomputable def shapePredecessor {a b : ℤ} {k : ℕ} {s t : TwoRowShape}
    (h : ShapeStep s t)
    (w : Walk a b k (twoRowEquiv s).val.1 (twoRowEquiv s).val.2) :
    Predecessors a b k (twoRowEquiv t).val.1 (twoRowEquiv t).val.2 := by
  exact
    if h₁ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 + 1 ∧
      (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 then
      .inl (.inl (.inr (reindexWalk rfl (by omega) h₁.2.symm w)))
    else if h₂ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 - 1 ∧
      (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 then
      .inl (.inl (.inl (reindexWalk rfl (by omega) h₂.2.symm w)))
    else if h₃ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 ∧
      (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 + 1 then
      .inr (reindexWalk rfl h₃.1.symm (by omega) w)
    else
      have h₄ := ((shapeStep_iff s t).mp h).resolve_left h₁ |>.resolve_left h₂ |>.resolve_left h₃
      .inl (.inr (reindexWalk rfl h₄.1.symm (by omega) w))

private noncomputable def walk_snoc_shape {a b : ℤ} {k : ℕ} {s t : TwoRowShape}
    (h : ShapeStep s t) (w : Walk a b k (twoRowEquiv s).val.1 (twoRowEquiv s).val.2) :
    Walk a b (k + 1) (twoRowEquiv t).val.1 (twoRowEquiv t).val.2 :=
  (walkSuccEquiv a b k _ _ (twoRowEquiv t).property).symm (shapePredecessor h w)

private theorem vertices_snoc_shape {a b : ℤ} {k : ℕ} {s t : TwoRowShape}
    (h : ShapeStep s t) (w : Walk a b k (twoRowEquiv s).val.1 (twoRowEquiv s).val.2) :
    walkVertices a b (k + 1) _ _ (walk_snoc_shape h w) =
      (twoRowEquiv t).val :: walkVertices a b k _ _ w := by
  rw [walkVertices, dif_pos (twoRowEquiv t).property, walk_snoc_shape, Equiv.apply_symm_apply]
  apply congrArg ((twoRowEquiv t).val :: ·)
  by_cases h₁ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 + 1 ∧
      (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2
  · simp only [shapePredecessor,dif_pos h₁,vertices_reindexWalk]
  · by_cases h₂ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 - 1 ∧
        (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2
    · simp only [shapePredecessor,dif_neg h₁,dif_pos h₂,vertices_reindexWalk]
    · by_cases h₃ : (twoRowEquiv t).val.1 = (twoRowEquiv s).val.1 ∧
          (twoRowEquiv t).val.2 = (twoRowEquiv s).val.2 + 1
      · simp only [shapePredecessor,dif_neg h₁,dif_neg h₂,dif_pos h₃,vertices_reindexWalk]
      · simp only [shapePredecessor,dif_neg h₁,dif_neg h₂,dif_neg h₃,vertices_reindexWalk]

/-- A scan history supplies one chamber step for each processed endpoint. -/
private def initialWalk : Walk 2 1 0 2 1 := by
  rw [Walk,if_pos (by decide)]
  exact ()

noncomputable def MatchingHistory.walk {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) :
    Walk 2 1 (2 * n - c) (twoRowEquiv t.shape).val.1 (twoRowEquiv t.shape).val.2 := by
  induction h with
  | initial =>
    exact reindexWalk (Nat.sub_self _).symm rfl rfl initialWalk
  | @advance j s t _ _ hshape ih =>
    have hj := j.isLt
    exact reindexWalk (by omega) rfl rfl (walk_snoc_shape hshape ih)

theorem MatchingHistory.walk_vertices {n : ℕ} {m : Matching n} {c : ℕ} {t : TableauAt m c}
    (h : MatchingHistory m c t) :
    walkVertices 2 1 (2 * n - c) _ _ h.walk =
      h.shapes.map (fun s => (twoRowEquiv s).val) := by
  induction h with
  | initial =>
    exact vertices_reindexWalk (Nat.sub_self (2 * n)).symm rfl rfl initialWalk
  | @advance j s t p _ hshape ih =>
    have hj := j.isLt
    have hk : (2 * n - (j.val + 1)) + 1 = 2 * n - j.val := by omega
    change walkVertices 2 1 _ _ _ (reindexWalk hk rfl rfl (walk_snoc_shape hshape p.walk)) =
      (twoRowEquiv t.shape).val :: p.shapes.map (fun s => (twoRowEquiv s).val)
    exact (vertices_reindexWalk hk rfl rfl _).trans
      ((vertices_snoc_shape hshape p.walk).trans (congrArg ((twoRowEquiv t.shape).val :: ·) ih))

noncomputable def matchingFullHistory {n : ℕ} (m : Matching n) (hf : (crossingGraph m).CliqueFree 3) :
    Σ t : TableauAt m 0, MatchingHistory m 0 t :=
  let h := matchingHistory_exists m hf 0 (Nat.zero_le _)
  ⟨Classical.choose h,Classical.choice (Classical.choose_spec h)⟩

/-- Forward direction of the matching-to-walk correspondence, including
both empty endpoints and the exact length, all inside the strict chamber. -/
noncomputable def matchingReturnWalk {n : ℕ} (m : Matching n) (hf : (crossingGraph m).CliqueFree 3) :
    Walk 2 1 (2 * n) 2 1 := by
  let hist := matchingFullHistory m hf
  let t := hist.1
  let ht := hist.2
  have he : t.shape = emptyShape := by
    obtain ⟨ha,hb⟩ := finalTableau_empty t
    apply Subtype.ext
    simp [TableauAt.shape,emptyShape,ha,hb]
  exact reindexWalk (Nat.sub_zero _) (congrArg (fun s => (twoRowEquiv s).val.1) he)
    (congrArg (fun s => (twoRowEquiv s).val.2) he) ht.walk

theorem matchingReturnWalk_vertices {n : ℕ} (m : Matching n) (hf : (crossingGraph m).CliqueFree 3) :
    walkVertices 2 1 (2 * n) 2 1 (matchingReturnWalk m hf) =
      (matchingFullHistory m hf).2.shapes.map (fun s => (twoRowEquiv s).val) := by
  let hist := matchingFullHistory m hf
  have he : hist.1.shape = emptyShape := by
    obtain ⟨ha,hb⟩ := finalTableau_empty hist.1
    apply Subtype.ext
    simp [TableauAt.shape,emptyShape,ha,hb]
  have hx : (twoRowEquiv hist.1.shape).val.1 = 2 :=
    congrArg (fun s => (twoRowEquiv s).val.1) he
  have hy : (twoRowEquiv hist.1.shape).val.2 = 1 :=
    congrArg (fun s => (twoRowEquiv s).val.2) he
  exact (vertices_reindexWalk (Nat.sub_zero _) hx hy hist.2.walk).trans hist.2.walk_vertices


end OMA.S_oeis_a194091

namespace MathToolbox.RowInsertion

open MathToolbox.Octant
open scoped List

/-- A standard tableau with at most two rows. Both rows are retained,
including empty rows, so the row index is always zero or one. -/
structure TwoRowTable where
  top : List ℕ
  bottom : List ℕ
  columns : Columns top bottom
  topOrder : top.Pairwise (· < ·)
  bottomOrder : bottom.Pairwise (· < ·)

def TwoRowTable.labels (t : TwoRowTable) : List ℕ := t.top ++ t.bottom

private theorem twoRow_length {a b : List ℕ} (hc : Columns a b) : b.length ≤ a.length := by
  induction hc with
  | nil => simp
  | cons _ _ ih => simpa only [List.length_cons] using Nat.succ_le_succ ih

def TwoRowTable.shape (t : TwoRowTable) : TwoRowShape :=
  ⟨(t.top.length,t.bottom.length), twoRow_length t.columns⟩

/-- Before the endpoint `j` is processed, all live labels are distinct
and strictly earlier than `j`. -/
def TwoRowTable.ValidAt (t : TwoRowTable) (j : ℕ) : Prop :=
  t.labels.Nodup ∧ ∀ x ∈ t.labels, x < j

theorem TwoRowTable.rows_strict (t : TwoRowTable) :
    ∀ r ∈ [t.top,t.bottom], r.Pairwise (· < ·) := by
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl
  · exact t.topOrder
  · exact t.bottomOrder

private theorem columns_append_top {a b : List ℕ} (hc : Columns a b) (x : ℕ) :
    Columns (a ++ [x]) b := by
  induction hc with
  | nil => exact Columns.nil _
  | cons hab _ ih => exact Columns.cons hab ih

private theorem columns_append_bottom {a b : List ℕ} (hc : Columns a b) (x : ℕ)
    (hlen : b.length < a.length) (ha : ∀ y ∈ a, y < x) :
    Columns a (b ++ [x]) := by
  induction hc with
  | nil a =>
    cases a with
    | nil => simp at hlen
    | cons y ys => exact Columns.cons (ha y (by simp)) (Columns.nil _)
  | cons hab _ ih =>
    exact Columns.cons hab (ih (by simpa using hlen) (fun y hy => ha y (by simp [hy])))

private theorem append_max_order {a : List ℕ} {x : ℕ}
    (ha : a.Pairwise (· < ·)) (hx : ∀ y ∈ a, y < x) : (a ++ [x]).Pairwise (· < ·) := by
  apply List.pairwise_append.mpr
  refine ⟨ha, by simp, ?_⟩
  intro u hu v hv
  obtain rfl : v = x := by simpa using hv
  exact hx u hu

private theorem valid_of_add_perm {p q : TwoRowTable} {j : ℕ}
    (hv : p.ValidAt j) (hp : List.Perm (j :: p.labels) q.labels) : q.ValidAt (j + 1) := by
  constructor
  · apply hp.nodup_iff.mp
    exact List.nodup_cons.mpr ⟨fun hm => (Nat.lt_irrefl j) (hv.2 j hm), hv.1⟩
  · intro x hx
    rcases List.mem_cons.mp (hp.mem_iff.mpr hx) with rfl | hm
    · exact Nat.lt_succ_self _
    · exact (hv.2 x hm).trans (Nat.lt_succ_self _)

/-- An added first-row box is filled by appending the current endpoint. -/
def TwoRowTable.addTop (p : TwoRowTable) (j : ℕ) (h : p.ValidAt j) : TwoRowTable :=
  ⟨p.top ++ [j], p.bottom, columns_append_top p.columns j,
    append_max_order p.topOrder (fun x hx => h.2 x (List.mem_append_left _ hx)), p.bottomOrder⟩

/-- An added second-row box is legal exactly if the old second row was
shorter than the first row. -/
def TwoRowTable.addBottom (p : TwoRowTable) (j : ℕ) (h : p.ValidAt j)
    (hlen : p.bottom.length < p.top.length) : TwoRowTable :=
  ⟨p.top, p.bottom ++ [j], columns_append_bottom p.columns j hlen
      (fun x hx => h.2 x (List.mem_append_left _ hx)), p.topOrder,
    append_max_order p.bottomOrder (fun x hx => h.2 x (List.mem_append_right _ hx))⟩

theorem addTop_perm (p : TwoRowTable) (j : ℕ) (h : p.ValidAt j) :
    List.Perm (j :: p.labels) (p.addTop j h).labels := by
  change List.Perm (j :: (p.top ++ p.bottom)) ((p.top ++ [j]) ++ p.bottom)
  rw [List.append_assoc]
  exact List.perm_middle.symm

theorem addBottom_perm (p : TwoRowTable) (j : ℕ) (h : p.ValidAt j)
    (hl : p.bottom.length < p.top.length) :
    List.Perm (j :: p.labels) (p.addBottom j h hl).labels := by
  change List.Perm (j :: (p.top ++ p.bottom)) (p.top ++ (p.bottom ++ [j]))
  rw [← List.append_assoc]
  exact (List.perm_append_singleton j _).symm

private theorem growRow_length (i : ℕ) (l : List ℕ) : (growRow i l).length = l.length := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a as ih => cases i <;> simp [growRow, ih]

private theorem cornerAt_top (p : TwoRowTable) (h : p.bottom.length < p.top.length) :
    CornerAt 0 [p.top,p.bottom] := by
  refine ⟨?_,?_⟩
  · intro he
    simp [he] at h
  · intro r hr
    have he : p.bottom = r := by simpa using hr
    subst r
    rw [List.length_dropLast]
    omega

private theorem cornerAt_bottom (p : TwoRowTable) (h : p.bottom ≠ []) :
    CornerAt 1 [p.top,p.bottom] := by exact ⟨h, by simp⟩

/-- Removing a legal outer corner by reverse insertion yields a valid
two-row tableau and an earlier live label to pair with the current endpoint. -/
theorem pullCorner (p : TwoRowTable) (j i : ℕ) (hv : p.ValidAt j)
    (hc : CornerAt i [p.top,p.bottom]) :
    ∃ q : TwoRowTable, ∃ x : ℕ,
      unpushAt i [p.top,p.bottom] = some ([q.top,q.bottom],x) ∧
      x < j ∧ q.ValidAt (j + 1) ∧ List.Perm (x :: q.labels) p.labels ∧
      [p.top.length,p.bottom.length] = growRow i [q.top.length,q.bottom.length] := by
  have hcols : ColumnOrdered [p.top,p.bottom] := ⟨p.columns,trivial⟩
  have hs : ∀ r ∈ [p.top,p.bottom], r.Pairwise (· < ·) := by
    intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl
    · exact p.topOrder
    · exact p.bottomOrder
  have hn : ([p.top,p.bottom] : List (List ℕ)).flatten.Nodup := by simpa [TwoRowTable.labels] using hv.1
  obtain ⟨rows,x,he,hcol,hr,hperm,_,hgrow⟩ :=
    unpushAt_tableau i p.top [p.bottom] hc hcols hs hn
  have hh : rows.length = 2 := by
    have h' := congrArg List.length hgrow
    simpa [growRow_length] using h'.symm
  obtain ⟨a,b,rfl⟩ : ∃ a b, rows = [a,b] := by
    rcases rows with _ | ⟨a,_ | ⟨b,t⟩⟩
    · simp at hh
    · simp at hh
    · have ht : t = [] := List.length_eq_zero_iff.mp (by simpa using hh)
      exact ⟨a,b,by rw [ht]⟩
  let q : TwoRowTable := ⟨a,b,hcol.1,hr a (by simp),hr b (by simp)⟩
  have hp : List.Perm (x :: q.labels) p.labels := by simpa [q,TwoRowTable.labels] using hperm
  have hnd := (List.nodup_cons.mp (hp.nodup_iff.mpr hv.1)).2
  refine ⟨q,x,he,hv.2 x (hp.mem_iff.mp (by simp)),⟨hnd,?_⟩,hp,by simpa [q] using hgrow⟩
  intro y hy
  exact (hv.2 y (hp.mem_iff.mp (by simp [hy]))).trans (Nat.lt_succ_self _)

/-- In the increasing-endpoint direction, an added box stores the current
endpoint; a removed box emits its partner. The two shapes determine the row. -/
def reverseEdit (j : ℕ) (p : TwoRowTable) (next : TwoRowShape) :
    Option (List (List ℕ) × Option ℕ) :=
  if p.top.length < next.val.1 then some ([p.top ++ [j],p.bottom],none)
  else if next.val.1 < p.top.length then
    (unpushAt 0 [p.top,p.bottom]).map (fun (rows,x) => (rows,some x))
  else if p.bottom.length < next.val.2 then some ([p.top,p.bottom ++ [j]],none)
  else (unpushAt 1 [p.top,p.bottom]).map (fun (rows,x) => (rows,some x))

/-- Every legal shape edge decodes successfully. A fill adds only the
current label, and a pull removes only an earlier label. -/
theorem reverseEdit_valid (p : TwoRowTable) (j : ℕ) (next : TwoRowShape)
    (hv : p.ValidAt j) (hs : ShapeStep p.shape next) :
    ∃ q : TwoRowTable, ∃ partner : Option ℕ,
      reverseEdit j p next = some ([q.top,q.bottom],partner) ∧ q.shape = next ∧
      q.ValidAt (j + 1) ∧
      (match partner with
        | none => List.Perm (j :: p.labels) q.labels
        | some x => x < j ∧ List.Perm (x :: q.labels) p.labels) := by
  rcases hs with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩
  · change next.val.1 = p.top.length + 1 at ha
    change next.val.2 = p.bottom.length at hb
    let q := p.addTop j hv
    have hp := addTop_perm p j hv
    refine ⟨q,none,?_,?_,valid_of_add_perm hv hp,hp⟩
    · simp [reverseEdit,ha,q,TwoRowTable.addTop]
    · apply Subtype.ext
      exact Prod.ext (by simpa [q,TwoRowTable.shape,TwoRowTable.addTop] using ha.symm) hb.symm
  · change p.top.length = next.val.1 + 1 at ha
    change next.val.2 = p.bottom.length at hb
    have hlen := next.property
    have hc := cornerAt_top p (by omega)
    obtain ⟨q,x,he,hx,hv',hp,hshape⟩ := pullCorner p j 0 hv hc
    have hq : p.top.length = q.top.length + 1 ∧ p.bottom.length = q.bottom.length := by
      simpa [growRow] using hshape
    refine ⟨q,some x,?_,?_,hv',hx,hp⟩
    · have h₁ : ¬p.top.length < next.val.1 := by omega
      have h₂ : next.val.1 < p.top.length := by omega
      simp [reverseEdit,h₁,h₂,he]
    · apply Subtype.ext
      exact Prod.ext (show q.top.length = next.val.1 by omega) (hq.2.symm.trans hb.symm)
  · change next.val.1 = p.top.length at ha
    change next.val.2 = p.bottom.length + 1 at hb
    have hlen := next.property
    let q := p.addBottom j hv (by omega)
    have hp : List.Perm (j :: p.labels) q.labels := addBottom_perm p j hv _
    refine ⟨q,none,?_,?_,valid_of_add_perm hv hp,hp⟩
    · simp [reverseEdit,ha,hb,q,TwoRowTable.addBottom]
    · apply Subtype.ext
      exact Prod.ext ha.symm (by simpa [q,TwoRowTable.shape,TwoRowTable.addBottom] using hb.symm)
  · change next.val.1 = p.top.length at ha
    change p.bottom.length = next.val.2 + 1 at hb
    have hc := cornerAt_bottom p (by intro he; simp [he] at hb)
    obtain ⟨q,x,he,hx,hv',hp,hshape⟩ := pullCorner p j 1 hv hc
    have hq : p.top.length = q.top.length ∧ p.bottom.length = q.bottom.length + 1 := by
      simpa [growRow] using hshape
    refine ⟨q,some x,?_,?_,hv',hx,hp⟩
    · have h₁ : ¬p.bottom.length < next.val.2 := by omega
      simp [reverseEdit,ha,h₁,he]
    · apply Subtype.ext
      exact Prod.ext (hq.1.symm.trans ha.symm) (show q.bottom.length = next.val.2 by omega)

/-- A decoded fill is undone by dropping the current maximum label. -/
theorem reverseEdit_restrict {p q : TwoRowTable} {j : ℕ} {t : TwoRowShape}
    (hv : p.ValidAt j) (he : reverseEdit j p t = some ([q.top,q.bottom],none)) :
    [q.top.filter (· < j),q.bottom.filter (· < j)] = [p.top,p.bottom] := by
  have ht : p.top.filter (· < j) = p.top :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hv.2 x (List.mem_append_left _ hx))
  have hb : p.bottom.filter (· < j) = p.bottom :=
    List.filter_eq_self.mpr fun x hx => decide_eq_true (hv.2 x (List.mem_append_right _ hx))
  unfold reverseEdit at he
  split at he
  · have hrows := congrArg Prod.fst (Option.some.inj he)
    have hh : p.top ++ [j] = q.top ∧ p.bottom = q.bottom := by simpa using hrows
    simp [← hh.1, ← hh.2, List.filter_append, ht, hb]
  · split at he
    · cases hu : unpushAt 0 [p.top,p.bottom] with
      | none => simp [hu] at he
      | some r => cases r; simp [hu] at he
    · split at he
      · have hrows := congrArg Prod.fst (Option.some.inj he)
        have hh : p.top = q.top ∧ p.bottom ++ [j] = q.bottom := by simpa using hrows
        simp [← hh.1, ← hh.2, List.filter_append, ht, hb]
      · cases hu : unpushAt 1 [p.top,p.bottom] with
        | none => simp [hu] at he
        | some r => cases r; simp [hu] at he

/-- A decoded pull is undone by inserting exactly the emitted partner. -/
theorem reverseEdit_insert {p q : TwoRowTable} {j x : ℕ} {t : TwoRowShape}
    (he : reverseEdit j p t = some ([q.top,q.bottom],some x)) :
    ∃ i, pushWithIndex x [q.top,q.bottom] = some ([p.top,p.bottom],i) := by
  have bridge (i : ℕ) (h : (unpushAt i [p.top,p.bottom]).map
      (fun (rows,y) => (rows,some y)) = some ([q.top,q.bottom],some x)) :
      pushWithIndex x [q.top,q.bottom] = some ([p.top,p.bottom],i) := by
    apply pushWithIndex_of_unpushAt (fun r hr => (p.rows_strict r hr).imp (fun h => h.le))
    cases hu : unpushAt i [p.top,p.bottom] with
    | none => simp [hu] at h
    | some a =>
      obtain ⟨rs,y⟩ := a
      simp only [hu,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
      simp only [h.1,h.2]
  unfold reverseEdit at he
  split at he
  · simp at he
  · split at he
    · exact ⟨0,bridge 0 he⟩
    · split at he
      · simp at he
      · exact ⟨1,bridge 1 he⟩

/-- Any recorded forward insertion is inverted by the shape-driven decoder,
which reads the appended row from the two consecutive shapes. -/
theorem reverseEdit_of_insert {p q : TwoRowTable} {j x i : ℕ}
    (h : pushWithIndex x [q.top,q.bottom] = some ([p.top,p.bottom],i)) :
    reverseEdit j p q.shape = some ([q.top,q.bottom],some x) := by
  have hu := unpushAt_of_pushWithIndex (fun r hr => (q.rows_strict r hr).imp (fun h => h.le)) h
  obtain ⟨hi,hlen⟩ := pushWithIndex_shape h
  have hb : i < 2 := hi
  have hi' : i = 0 ∨ i = 1 := by omega
  rcases hi' with rfl | rfl
  · have hs : p.top.length = q.top.length + 1 ∧ p.bottom.length = q.bottom.length := by
      simpa [growRow] using hlen
    have h₁ : ¬p.top.length < q.top.length := by omega
    have h₂ : q.top.length < p.top.length := by omega
    simp [reverseEdit,TwoRowTable.shape,h₁,h₂,hu]
  · have hs : p.top.length = q.top.length ∧ p.bottom.length = q.bottom.length + 1 := by
      simpa [growRow] using hlen
    have h₁ : ¬p.bottom.length < q.bottom.length := by omega
    simp [reverseEdit,TwoRowTable.shape,hs.1,h₁,hu]

/-- The decoder also inverts a forward deletion of the current maximum.
The difference of shapes identifies which row receives it back. -/
theorem reverseEdit_of_restrict {p q : TwoRowTable} {j : ℕ} (hq : q.ValidAt (j + 1))
    (hj : j ∈ q.labels)
    (ht : p.top = q.top.filter (· < j)) (hb : p.bottom = q.bottom.filter (· < j)) :
    reverseEdit j p q.shape = some ([q.top,q.bottom],none) := by
  have hdis := List.nodup_append.mp hq.1
  have htop : ∀ x ∈ q.top, x ≤ j := fun x hx =>
    Nat.le_of_lt_succ (hq.2 x (List.mem_append_left _ hx))
  have hbot : ∀ x ∈ q.bottom, x ≤ j := fun x hx =>
    Nat.le_of_lt_succ (hq.2 x (List.mem_append_right _ hx))
  have noDelete (r : List ℕ) (hn : j ∉ r) (h : ∀ x ∈ r, x ≤ j) :
      r.filter (· < j) = r := List.filter_eq_self.mpr fun x hx =>
    decide_eq_true (lt_of_le_of_ne (h x hx) (fun he => hn (he ▸ hx)))
  rcases List.mem_append.mp hj with h | h
  · have hnb : j ∉ q.bottom := fun he => hdis.2.2 j h j he rfl
    obtain ⟨hl,hf⟩ := row_max_filter q.topOrder h htop
    have he : p.top ++ [j] = q.top := by
      rw [ht,hf]
      exact List.dropLast_append_getLast? j (by simp [hl])
    have hlt : p.top.length < q.top.length := by
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_singleton] at hh
      omega
    have hb' : p.bottom = q.bottom := hb.trans (noDelete _ hnb hbot)
    simp [reverseEdit,TwoRowTable.shape,hlt,he,hb']
  · have hnt : j ∉ q.top := fun he => hdis.2.2 j he j h rfl
    obtain ⟨hl,hf⟩ := row_max_filter q.bottomOrder h hbot
    have he : p.bottom ++ [j] = q.bottom := by
      rw [hb,hf]
      exact List.dropLast_append_getLast? j (by simp [hl])
    have hlt : p.bottom.length < q.bottom.length := by
      have hh := congrArg List.length he
      simp only [List.length_append,List.length_singleton] at hh
      omega
    have ht' : p.top = q.top := ht.trans (noDelete _ hnt htop)
    simp [reverseEdit,TwoRowTable.shape,ht',hlt,he]

def pairLabels (pairs : List (ℕ × ℕ)) : List ℕ :=
  pairs.flatMap (fun e => [e.1,e.2])

/-- Processed endpoints split between the live tableau and completed
pairs, with no lost or duplicated endpoint. -/
structure ReverseLedger (j : ℕ) where
  table : TwoRowTable
  valid : table.ValidAt j
  pairs : List (ℕ × ℕ)
  ordered : ∀ e ∈ pairs, e.1 < e.2
  cover : List.Perm (table.labels ++ pairLabels pairs) (List.range j)

def ReverseLedger.initial : ReverseLedger 0 :=
  ⟨⟨[],[],Columns.nil _,by simp,by simp⟩,by simp [TwoRowTable.ValidAt,TwoRowTable.labels],
    [],by simp,by simp [TwoRowTable.labels,pairLabels]⟩

def recordPartner (j : ℕ) (partner : Option ℕ) (pairs : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  match partner with
  | none => pairs
  | some x => (x,j) :: pairs

/-- The shape-driven reverse operation extends the disjoint endpoint
partition by exactly the newly processed endpoint. -/
theorem ReverseLedger.step {j : ℕ} (p : ReverseLedger j) (next : TwoRowShape)
    (hs : ShapeStep p.table.shape next) :
    ∃ q : ReverseLedger (j + 1), ∃ partner : Option ℕ,
      reverseEdit j p.table next = some ([q.table.top,q.table.bottom],partner) ∧
      q.table.shape = next ∧ q.pairs = recordPartner j partner p.pairs := by
  obtain ⟨q,partner,he,hshape,hvalid,hlabels⟩ := reverseEdit_valid p.table j next p.valid hs
  have finish : List.Perm (j :: (p.table.labels ++ pairLabels p.pairs)) (List.range (j + 1)) := by
    rw [List.range_succ]
    exact (p.cover.cons j).trans (List.perm_append_singleton j _).symm
  cases partner with
  | none =>
    have hc : List.Perm (q.labels ++ pairLabels p.pairs) (List.range (j + 1)) :=
      (hlabels.symm.append_right _).trans finish
    exact ⟨⟨q,hvalid,p.pairs,p.ordered,hc⟩,none,he,hshape,rfl⟩
  | some x =>
    obtain ⟨hx,hp⟩ := hlabels
    have horder : ∀ e ∈ (x,j) :: p.pairs, e.1 < e.2 := by
      intro e hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hx
      · exact p.ordered e hm
    have hp' : List.Perm (q.labels ++ pairLabels ((x,j) :: p.pairs))
        (j :: (p.table.labels ++ pairLabels p.pairs)) := by
      change List.Perm (q.labels ++ x :: j :: pairLabels p.pairs) _
      calc
        _ ~ x :: (q.labels ++ j :: pairLabels p.pairs) := List.perm_middle
        _ ~ x :: j :: (q.labels ++ pairLabels p.pairs) := (List.perm_middle).cons x
        _ ~ j :: x :: (q.labels ++ pairLabels p.pairs) := List.Perm.swap j x _
        _ ~ _ := (hp.append_right _).cons j
    exact ⟨⟨q,hvalid,(x,j) :: p.pairs,horder,hp'.trans finish⟩,some x,he,hshape,rfl⟩

/-- A shape route in the increasing-endpoint direction, starting empty. -/
inductive ReverseRoute : ℕ → TwoRowShape → Type
  | empty : ReverseRoute 0 ⟨(0,0),le_rfl⟩
  | step {j s t} : ReverseRoute j s → ShapeStep s t → ReverseRoute (j + 1) t

/-- Route shapes with the terminal cut first. -/
noncomputable def ReverseRoute.shapes {j : ℕ} {s : TwoRowShape} (r : ReverseRoute j s) : List TwoRowShape := by
  induction r with
  | empty => exact [⟨(0,0),le_rfl⟩]
  | @step j s t _ _ ih => exact t :: ih

/-- The decoding certificate retains the actual intermediate ledgers and
the partner emitted at each edge of this particular route. -/
inductive Decodes : {j : ℕ} → {s : TwoRowShape} → ReverseRoute j s → ReverseLedger j → Prop
  | empty : Decodes ReverseRoute.empty ReverseLedger.initial
  | step {j s t} {route : ReverseRoute j s} {hs : ShapeStep s t}
      {p : ReverseLedger j} {q : ReverseLedger (j + 1)} {partner : Option ℕ} :
      Decodes route p →
      reverseEdit j p.table t = some ([q.table.top,q.table.bottom],partner) →
      q.table.shape = t → q.pairs = recordPartner j partner p.pairs →
      Decodes (ReverseRoute.step route hs) q

theorem Decodes.shape {j : ℕ} {s : TwoRowShape} {h : ReverseRoute j s} {p : ReverseLedger j}
    (hd : Decodes h p) : p.table.shape = s := by
  cases hd with
  | empty => rfl
  | step _ _ hs _ => exact hs

/-- A whole route can be decoded, maintaining the exact endpoint ledger. -/
theorem ReverseRoute.decode {j : ℕ} {s : TwoRowShape} (h : ReverseRoute j s) :
    ∃ p : ReverseLedger j, Decodes h p := by
  induction h with
  | empty => exact ⟨ReverseLedger.initial,Decodes.empty⟩
  | step _ hs ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,_,he,hq,hpairs⟩ := p.step _ (hp.shape.symm ▸ hs)
    exact ⟨q,Decodes.step hp he hq hpairs⟩

/-- The two row arrays determine the tableau, since its other fields are proofs. -/
theorem TwoRowTable.ext_rows {p q : TwoRowTable}
    (h : [p.top,p.bottom] = [q.top,q.bottom]) : p = q := by
  obtain ⟨ha,hb⟩ : p.top = q.top ∧ p.bottom = q.bottom := by simpa using h
  cases p
  cases q
  cases ha
  cases hb
  rfl

private theorem ReverseLedger.ext_data {j : ℕ} {p q : ReverseLedger j}
    (ht : p.table = q.table) (hp : p.pairs = q.pairs) : p = q := by
  cases p
  cases q
  cases ht
  cases hp
  rfl

/-- Decoding a fixed route is deterministic, including the order in which
completed pairs are recorded. -/
theorem Decodes.unique {j : ℕ} {s : TwoRowShape} {route : ReverseRoute j s}
    {p q : ReverseLedger j} (hp : Decodes route p) (hq : Decodes route q) : p = q := by
  induction hp with
  | empty => cases hq; rfl
  | step hprev he _ hpair ih =>
    cases hq with
    | step hprev' he' _ hpair' =>
      have hp := ih hprev'
      cases hp
      have hh := Option.some.inj (he.symm.trans he')
      have hrows := TwoRowTable.ext_rows (congrArg Prod.fst hh)
      have hpairs := hpair.trans ((congrArg (fun o => recordPartner _ o _) (congrArg Prod.snd hh)).trans hpair'.symm)
      exact ReverseLedger.ext_data hrows hpairs

/-- If the route returns to empty, the ordered emitted pairs cover exactly
the labels below its length, each once. -/
theorem ReverseRoute.complete {j : ℕ} (h : ReverseRoute j ⟨(0,0),le_rfl⟩) :
    ∃ pairs : List (ℕ × ℕ), (∀ e ∈ pairs, e.1 < e.2) ∧
      List.Perm (pairLabels pairs) (List.range j) := by
  obtain ⟨p,hp⟩ := h.decode
  have he := congrArg Subtype.val hp.shape
  have ha : p.table.top = [] := List.length_eq_zero_iff.mp (congrArg Prod.fst he)
  have hb : p.table.bottom = [] := List.length_eq_zero_iff.mp (congrArg Prod.snd he)
  exact ⟨p.pairs,p.ordered,by simpa [TwoRowTable.labels,ha,hb] using p.cover⟩

/-- Every emitted pair at cut `j` has right endpoint below `j`. -/
theorem ReverseLedger.right_lt {j : ℕ} (p : ReverseLedger j) {e : ℕ × ℕ}
    (he : e ∈ p.pairs) : e.2 < j := by
  apply List.mem_range.mp
  apply p.cover.mem_iff.mp
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e,he,by simp⟩)

/-- The live labels are exactly the processed labels that are not yet in
a completed pair. -/
theorem ReverseLedger.mem_live {j x : ℕ} (p : ReverseLedger j) :
    x ∈ p.table.labels ↔ x < j ∧ x ∉ pairLabels p.pairs := by
  have hn := List.nodup_append.mp (p.cover.nodup_iff.mpr List.nodup_range)
  constructor
  · intro h
    exact ⟨List.mem_range.mp (p.cover.mem_iff.mp (List.mem_append_left _ h)),
      fun hp => hn.2.2 x h x hp rfl⟩
  · rintro ⟨h, hp⟩
    exact (List.mem_append.mp (p.cover.mem_iff.mpr (List.mem_range.mpr h))).resolve_right hp

/-- One can recover the previously emitted pairs from a later state
by filtering on their right endpoint. -/
theorem ReverseLedger.pairs_before_step {j : ℕ} (p : ReverseLedger j) (o : Option ℕ) :
    (recordPartner j o p.pairs).filter (fun e => e.2 < j) = p.pairs := by
  have hf : p.pairs.filter (fun e => e.2 < j) = p.pairs :=
    List.filter_eq_self.mpr fun _ he => decide_eq_true (p.right_lt he)
  cases o with
  | none => exact hf
  | some x => simpa [recordPartner] using hf

/-- Every prefix has its actual ledger. Its emitted pairs are exactly the
final list restricted by the prefix's right-endpoint cutoff. -/
theorem Decodes.earlierCut {j : ℕ} {s : TwoRowShape} {route : ReverseRoute j s}
    {p : ReverseLedger j} (h : Decodes route p) (k : ℕ) (hk : k ≤ j) :
    ∃ t : TwoRowShape, ∃ r : ReverseRoute k t, ∃ q : ReverseLedger k,
      Decodes r q ∧ q.pairs = p.pairs.filter (fun e => e.2 < k) := by
  induction h with
  | empty =>
    have he : k = 0 := by omega
    subst k
    exact ⟨_,_,_,Decodes.empty,rfl⟩
  | @step j s t r hs p q o hp he hshape hpairs ih =>
    by_cases hh : k = j + 1
    · subst k
      have hf : q.pairs.filter (fun e => e.2 < j + 1) = q.pairs :=
        List.filter_eq_self.mpr fun _ hm => decide_eq_true (q.right_lt hm)
      exact ⟨t,ReverseRoute.step r hs,q,Decodes.step hp he hshape hpairs,hf.symm⟩
    · have hj : k ≤ j := by omega
      obtain ⟨t',r',q',hd,hq⟩ := ih hj
      refine ⟨t',r',q',hd,?_⟩
      rw [hq,hpairs]
      cases o with
      | none => rfl
      | some x =>
        have hnot : ¬j < k := by omega
        simp [recordPartner,hnot]

private theorem walk_inside {n : ℕ} {x y : ℤ} (w : Walk 2 1 n x y) : inside x y := by
  by_contra h
  have he : Walk 2 1 n x y = Empty := by cases n <;> simp [Walk,h]
  exact (cast he w).elim

private def startChamber : ChamberPoint := ⟨(2,1),by decide⟩

/-- Translate a shape back to its strict chamber coordinates. -/
def shapePoint (s : TwoRowShape) : ℤ × ℤ := (twoRowEquiv s).val

theorem walkVertices_cons {a b : ℤ} {k : ℕ} {x y : ℤ} (w : Walk a b k x y) :
    walkVertices a b k x y w = (x,y) :: (walkVertices a b k x y w).tail := by
  cases k <;> rw [walkVertices] <;> rfl

/-- Read the successive predecessor choices from the final vertex back
to the initial vertex, extending an increasing-endpoint shape route. -/
theorem Walk.reverseRouteAux {k j : ℕ} {p : ChamberPoint}
    (w : Walk 2 1 k p.val.1 p.val.2) (h : ReverseRoute j (twoRowEquiv.symm p)) :
    ∃ r : ReverseRoute (j + k) ⟨(0,0),le_rfl⟩,
      r.shapes.reverse.map shapePoint =
        h.shapes.reverse.map shapePoint ++ (walkVertices 2 1 k p.val.1 p.val.2 w).tail := by
  induction k generalizing j p with
  | zero =>
    have he : p = startChamber := by
      by_contra hn
      have hne : ¬(inside p.val.1 p.val.2 ∧ p.val.1 = 2 ∧ p.val.2 = 1) := by
        rintro ⟨_,hx,hy⟩
        exact hn (Subtype.ext (Prod.ext hx hy))
      rw [Walk,if_neg hne] at w
      exact w.elim
    subst p
    refine ⟨h,?_⟩
    exact (List.append_nil (h.shapes.reverse.map shapePoint)).symm
  | succ k ih =>
    have advance (x y : ℤ) (tail : Walk 2 1 k x y)
        (hd : (x = p.val.1 + 1 ∧ y = p.val.2) ∨ (x = p.val.1 - 1 ∧ y = p.val.2) ∨
          (x = p.val.1 ∧ y = p.val.2 + 1) ∨ (x = p.val.1 ∧ y = p.val.2 - 1))
        (hw : (walkVertices 2 1 (k + 1) p.val.1 p.val.2 w).tail =
          walkVertices 2 1 k x y tail) :
        ∃ r : ReverseRoute (j + (k + 1)) ⟨(0,0),le_rfl⟩,
          r.shapes.reverse.map shapePoint =
            h.shapes.reverse.map shapePoint ++ (walkVertices 2 1 (k + 1) p.val.1 p.val.2 w).tail := by
      let prev : ChamberPoint := ⟨(x,y),walk_inside tail⟩
      have hs : ShapeStep (twoRowEquiv.symm p) (twoRowEquiv.symm prev) := by
        apply (shapeStep_iff _ _).mpr
        simpa only [Equiv.apply_symm_apply] using hd
      rw [show j + (k + 1) = (j + 1) + k by omega]
      obtain ⟨r,hr⟩ := ih (p := prev) tail (ReverseRoute.step h hs)
      refine ⟨r,hr.trans ?_⟩
      change ((twoRowEquiv.symm prev :: h.shapes).reverse.map shapePoint ++ _) = _
      have hpoint : shapePoint (twoRowEquiv.symm prev) = (x,y) := by
        simp [shapePoint,prev]
      rw [hw,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,hpoint,List.append_assoc]
      exact congrArg (h.shapes.reverse.map shapePoint ++ ·) (walkVertices_cons tail).symm
    rcases hh : walkSuccEquiv 2 1 k p.val.1 p.val.2 p.property w with ((u | u) | u) | u
    · exact advance _ _ u (Or.inl ⟨rfl,rfl⟩) (by simp [walkVertices,p.property,hh])
    · exact advance _ _ u (Or.inr (Or.inl ⟨rfl,rfl⟩)) (by simp [walkVertices,p.property,hh])
    · exact advance _ _ u (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))) (by simp [walkVertices,p.property,hh])
    · exact advance _ _ u (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))) (by simp [walkVertices,p.property,hh])

private theorem exposesRoute {j : ℕ} (w : Walk 2 1 j 2 1) :
    ∃ r : ReverseRoute j ⟨(0,0),le_rfl⟩,
      r.shapes.reverse.map shapePoint = walkVertices 2 1 j 2 1 w := by
  have h := Walk.reverseRouteAux (p := startChamber) w (j := 0) ReverseRoute.empty
  rw [Nat.zero_add] at h
  obtain ⟨r,hr⟩ := h
  refine ⟨r,hr.trans ?_⟩
  exact (walkVertices_cons w).symm

/-- A strict-octant return walk decodes into ordered pairs that partition
its endpoint labels. -/
noncomputable def returnWalkRoute {j : ℕ} (w : Walk 2 1 j 2 1) :
    ReverseRoute j ⟨(0,0),le_rfl⟩ := Classical.choose (exposesRoute w)

theorem returnWalkRoute_vertices {j : ℕ} (w : Walk 2 1 j 2 1) :
    (returnWalkRoute w).shapes.reverse.map shapePoint = walkVertices 2 1 j 2 1 w :=
  Classical.choose_spec (exposesRoute w)

/-- Keep the terminal ledger and its certificate tied to the actual walk,
so no arbitrary perfect matching can replace the decoded one. -/
noncomputable def returnWalkLedger {j : ℕ} (w : Walk 2 1 j 2 1) : ReverseLedger j :=
  Classical.choose (returnWalkRoute w).decode

theorem returnWalkLedger_decodes {j : ℕ} (w : Walk 2 1 j 2 1) :
    Decodes (returnWalkRoute w) (returnWalkLedger w) :=
  Classical.choose_spec (returnWalkRoute w).decode

theorem returnWalkLedger_cover {j : ℕ} (w : Walk 2 1 j 2 1) :
    List.Perm (pairLabels (returnWalkLedger w).pairs) (List.range j) := by
  let p := returnWalkLedger w
  have he := congrArg Subtype.val (returnWalkLedger_decodes w).shape
  have ha : p.table.top = [] := List.length_eq_zero_iff.mp (congrArg Prod.fst he)
  have hb : p.table.bottom = [] := List.length_eq_zero_iff.mp (congrArg Prod.snd he)
  simpa [TwoRowTable.labels,ha,hb] using p.cover

theorem returnWalk_pairs {j : ℕ} (w : Walk 2 1 j 2 1) :
    ∃ pairs : List (ℕ × ℕ), (∀ e ∈ pairs, e.1 < e.2) ∧
      List.Perm (pairLabels pairs) (List.range j) :=
  ⟨_, (returnWalkLedger w).ordered, returnWalkLedger_cover w⟩

def PartnerRel (pairs : List (ℕ × ℕ)) (x y : ℕ) : Prop :=
  (x,y) ∈ pairs ∨ (y,x) ∈ pairs

theorem partnerRel_mem {pairs : List (ℕ × ℕ)} {x y : ℕ} (h : PartnerRel pairs x y) :
    x ∈ pairLabels pairs ∧ y ∈ pairLabels pairs := by
  rcases h with h | h
  · exact ⟨List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩,List.mem_flatMap.mpr ⟨(x,y),h,by simp⟩⟩
  · exact ⟨List.mem_flatMap.mpr ⟨(y,x),h,by simp⟩,List.mem_flatMap.mpr ⟨(y,x),h,by simp⟩⟩

theorem partnerRel_exists {pairs : List (ℕ × ℕ)} {x : ℕ} (h : x ∈ pairLabels pairs) :
    ∃ y, PartnerRel pairs x y := by
  obtain ⟨⟨a,b⟩,he,hx⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,Or.inl he⟩
  · exact ⟨a,Or.inr he⟩

theorem partnerRel_ne {pairs : List (ℕ × ℕ)} {x y : ℕ}
    (horder : ∀ e ∈ pairs, e.1 < e.2) (h : PartnerRel pairs x y) : x ≠ y := by
  intro he
  subst y
  exact (Nat.lt_irrefl x) (horder (x,x) (h.elim id id))

theorem partnerRel_unique {pairs : List (ℕ × ℕ)} (hn : (pairLabels pairs).Nodup)
    {x y z : ℕ} (hy : PartnerRel pairs x y) (hz : PartnerRel pairs x z) : y = z := by
  induction pairs with
  | nil => simp [PartnerRel] at hy
  | cons e tail ih =>
    rcases e with ⟨a,b⟩
    change (a :: b :: pairLabels tail).Nodup at hn
    obtain ⟨ha, htail⟩ := List.nodup_cons.mp hn
    obtain ⟨hb, hh⟩ := List.nodup_cons.mp htail
    have split (u v : ℕ) : PartnerRel ((a,b) :: tail) u v ↔
        (u = a ∧ v = b) ∨ (u = b ∧ v = a) ∨ PartnerRel tail u v := by
      simp only [PartnerRel,List.mem_cons,Prod.mk.injEq]
      tauto
    have hna : a ∉ pairLabels tail := fun hm => ha (List.mem_cons_of_mem _ hm)
    have hne : a ≠ b := fun he => ha (by simp [he])
    rcases (split x y).mp hy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | hyt <;>
      rcases (split _ z).mp hz with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ | hzt
    · exact h₂.symm
    · exact (hne h₁).elim
    · exact (hna (partnerRel_mem hzt).1).elim
    · exact (hne h₁.symm).elim
    · exact h₂.symm
    · exact (hb (partnerRel_mem hzt).1).elim
    · exact (hna (h₁ ▸ (partnerRel_mem hyt).1)).elim
    · exact (hb (h₁ ▸ (partnerRel_mem hyt).1)).elim
    · exact ih hh hyt hzt


end MathToolbox.RowInsertion

namespace OMA.S_oeis_a194091

open MathToolbox.RowInsertion MathToolbox.Octant

/-- Ordered, disjoint pairs that cover the endpoints determine the
fixed-point-free involution used in the problem statement. -/
noncomputable def matchingFromPairs {n : ℕ} (pairs : List (ℕ × ℕ))
    (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n))) : Matching n := by
  have he (i : Fin (2 * n)) : ∃ x, PartnerRel pairs i.val x :=
    partnerRel_exists (hc.mem_iff.mpr (List.mem_range.mpr i.isLt))
  let f (i : Fin (2 * n)) : Fin (2 * n) :=
    ⟨Classical.choose (he i), List.mem_range.mp (hc.mem_iff.mp (partnerRel_mem (Classical.choose_spec (he i))).2)⟩
  have hf (i : Fin (2 * n)) : PartnerRel pairs i.val (f i).val := Classical.choose_spec (he i)
  have hn := hc.nodup_iff.mpr List.nodup_range
  exact ⟨f,fun i => Fin.ext (partnerRel_unique hn (hf (f i)) (Or.symm (hf i))),
    fun i hi => partnerRel_ne ho (hf i) (congrArg Fin.val hi.symm)⟩

theorem matchingFromPairs_partner {n : ℕ} {pairs : List (ℕ × ℕ)}
    (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n))) (i : Fin (2 * n)) :
    PartnerRel pairs i.val ((matchingFromPairs pairs ho hc).val i).val := by
  unfold matchingFromPairs
  exact Classical.choose_spec _

theorem matchingFromPairs_partner_iff {n : ℕ} {pairs : List (ℕ × ℕ)}
    (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n))) (i k : Fin (2 * n)) :
    (matchingFromPairs pairs ho hc).val i = k ↔ PartnerRel pairs i.val k.val := by
  constructor
  · rintro rfl
    exact matchingFromPairs_partner ho hc i
  · intro h
    exact Fin.ext (partnerRel_unique (hc.nodup_iff.mpr List.nodup_range)
      (matchingFromPairs_partner ho hc i) h)

/-- Reconstruction produces an actual matching of the endpoint labels. -/
noncomputable def matchingOfReturnWalk {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) : Matching n :=
  matchingFromPairs (returnWalkLedger w).pairs (returnWalkLedger w).ordered (returnWalkLedger_cover w)

private theorem mem_completed_iff {n : ℕ} {pairs : List (ℕ × ℕ)}
    (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n))) (i : Fin (2 * n)) (k : ℕ) :
    i.val ∈ pairLabels (pairs.filter (fun e => e.2 < k)) ↔
      i.val < k ∧ ((matchingFromPairs pairs ho hc).val i).val < k := by
  let r := (matchingFromPairs pairs ho hc).val i
  constructor
  · intro hm
    obtain ⟨⟨a,b⟩,he,hi⟩ := List.mem_flatMap.mp hm
    obtain ⟨hm,hb⟩ := List.mem_filter.mp he
    have hbk : b < k := of_decide_eq_true hb
    have hak := (ho (a,b) hm).trans hbk
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with hi | hi
    · have h : PartnerRel pairs i.val b := Or.inl (by simpa only [hi] using hm)
      have hh := partnerRel_unique (hc.nodup_iff.mpr List.nodup_range)
        (matchingFromPairs_partner ho hc i) h
      exact ⟨by omega,hh ▸ hbk⟩
    · have h : PartnerRel pairs i.val a := Or.inr (by simpa only [hi] using hm)
      have hh := partnerRel_unique (hc.nodup_iff.mpr List.nodup_range)
        (matchingFromPairs_partner ho hc i) h
      exact ⟨by omega,hh ▸ hak⟩
  · rintro ⟨hi,hr⟩
    rcases matchingFromPairs_partner ho hc i with h | h
    · exact List.mem_flatMap.mpr ⟨(i.val,r.val),List.mem_filter.mpr ⟨h,decide_eq_true hr⟩,by simp⟩
    · exact List.mem_flatMap.mpr ⟨(r.val,i.val),List.mem_filter.mpr ⟨h,decide_eq_true hi⟩,by simp⟩

/-- In every decoded prefix, live tableau labels are exactly the active
left endpoints of the final reconstructed matching. -/
theorem decoded_prefix_live {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) {k : ℕ}
    (hk : k ≤ 2 * n) :
    ∃ s : TwoRowShape, ∃ route : ReverseRoute k s, ∃ p : ReverseLedger k,
      Decodes route p ∧ ∀ x, x ∈ p.table.labels ↔ x ∈ activeWord (matchingOfReturnWalk w) k := by
  obtain ⟨s,r,p,hd,hp⟩ := (returnWalkLedger_decodes w).earlierCut k hk
  let m := matchingOfReturnWalk w
  refine ⟨s,r,p,hd,?_⟩
  intro x
  constructor
  · intro hx
    obtain ⟨hxl,hxp⟩ := p.mem_live.mp hx
    let i : Fin (2 * n) := ⟨x,hxl.trans_le hk⟩
    have hr : k ≤ (m.val i).val := by
      by_contra! hlt
      apply hxp
      rw [hp]
      exact (mem_completed_iff (returnWalkLedger w).ordered (returnWalkLedger_cover w) i k).mpr
        ⟨hxl,hlt⟩
    apply List.mem_map.mpr
    refine ⟨m.val i,?_,congrArg Fin.val (m.property.1 i)⟩
    rw [mem_activeRights, m.property.1 i]
    exact ⟨hxl,hr⟩
  · intro hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hl,hk'⟩ := mem_activeRights.mp hr
    apply p.mem_live.mpr
    refine ⟨hl,?_⟩
    rw [hp]
    intro hm
    have h := (mem_completed_iff (returnWalkLedger w).ordered (returnWalkLedger_cover w) (m.val r) k).mp hm
    have hlt : (m.val (m.val r)).val < k := h.2
    rw [m.property.1 r] at hlt
    exact (Nat.not_lt_of_ge hk') hlt


/-- At an actual shape edge, the final pair list identifies the endpoint
operation, and the local inverses replay that edge in the other direction. -/
theorem decoded_replay_step {n j : ℕ} (e : Fin (2 * n)) (hej : e.val = j)
    {pairs : List (ℕ × ℕ)} (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n)))
    {p : ReverseLedger j} {q : ReverseLedger (j + 1)} {o : Option ℕ} {t : TwoRowShape}
    (he : reverseEdit j p.table t = some ([q.table.top,q.table.bottom],o))
    (hq : q.pairs = recordPartner j o p.pairs)
    (hprefix : q.pairs = pairs.filter (fun a => a.2 < j + 1))
    (ht : CutTrace (activeWord (matchingFromPairs pairs ho hc) (j + 1)) [q.table.top,q.table.bottom]) :
    let m := matchingFromPairs pairs ho hc
    ((m.val e < e ∧ ∃ i, pushWithIndex (m.val e).val [q.table.top,q.table.bottom] =
      some ([p.table.top,p.table.bottom],i)) ∨
      (e < m.val e ∧ p.table.top = q.table.top.filter (· < j) ∧
        p.table.bottom = q.table.bottom.filter (· < j))) ∧
      CutTrace (activeWord m j) [p.table.top,p.table.bottom] := by
  let m := matchingFromPairs pairs ho hc
  cases o with
  | none =>
    have hmem : j ∉ pairLabels q.pairs := by
      rw [hq]
      intro hm
      obtain ⟨⟨a,b⟩,hab,hm⟩ := List.mem_flatMap.mp hm
      have hb : b < j := p.right_lt hab
      have ha := (p.ordered (a,b) hab).trans hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    have hclose : e < m.val e := by
      change e.val < (m.val e).val
      by_contra! h
      apply hmem
      rw [hprefix]
      have hm := (mem_completed_iff ho hc e (j + 1)).mpr
        ⟨by omega, show (m.val e).val < j + 1 from by omega⟩
      simpa only [hej] using hm
    have hh := activeWord_close m e hclose
    rw [hej] at hh
    have hrows := reverseEdit_restrict p.valid he
    have hrows' : q.table.top.filter (· < j) = p.table.top ∧
        q.table.bottom.filter (· < j) = p.table.bottom := by simpa using hrows
    refine ⟨Or.inr ⟨hclose,hrows'.1.symm,hrows'.2.symm⟩,?_⟩
    rw [hh]
    have h := CutTrace.restrict j ht
    change CutTrace ((activeWord m (j + 1)).filter (· < j))
      [q.table.top.filter (· < j),q.table.bottom.filter (· < j)] at h
    rwa [hrows] at h
  | some x =>
    have hpair : (x,j) ∈ pairs := by
      have h : (x,j) ∈ pairs.filter (fun a => a.2 < j + 1) := by
        rw [← hprefix,hq]
        simp [recordPartner]
      exact (List.mem_filter.mp h).1
    have hxj := ho (x,j) hpair
    let i : Fin (2 * n) := ⟨x,hxj.trans_le (show j ≤ 2 * n from by omega)⟩
    have hi : m.val e = i := (matchingFromPairs_partner_iff ho hc e i).mpr (Or.inr (by simpa only [hej] using hpair))
    have hopen : m.val e < e := by
      rw [hi]
      exact show x < e.val from hej.symm ▸ hxj
    have hh := activeWord_open m e hopen
    rw [hej,hi] at hh
    obtain ⟨idx,hpush⟩ := reverseEdit_insert he
    refine ⟨Or.inl ⟨hopen,idx,?_⟩,?_⟩
    · change pushWithIndex (m.val e).val _ = _
      rw [hi]
      exact hpush
    · rw [hh]
      have hp' : List.Perm (x :: q.table.labels) p.table.labels := by
        have hp := push_perm (some x) [q.table.top,q.table.bottom]
        rw [push_of_pushWithIndex hpush] at hp
        simpa [TwoRowTable.labels] using hp
      exact CutTrace.insert ht q.table.rows_strict
        (by simpa [TwoRowTable.labels] using hp'.nodup_iff.mpr p.valid.1) hpush

/-- Starting at the terminal ledger, replay all decoded edges toward the
initial ledger. This recovers the actual ordered active words at every cut. -/
theorem decoded_replay {n j : ℕ} {s : TwoRowShape} {route : ReverseRoute j s}
    {q : ReverseLedger j} (hd : Decodes route q) (hj : j ≤ 2 * n)
    {pairs : List (ℕ × ℕ)} (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n)))
    (hp : q.pairs = pairs.filter (fun a => a.2 < j))
    (ht : CutTrace (activeWord (matchingFromPairs pairs ho hc) j) [q.table.top,q.table.bottom])
    (k : ℕ) (hk : k ≤ j) :
    ∃ a b, a.Pairwise (· < ·) ∧ b.Pairwise (· < ·) ∧
      CutTrace (activeWord (matchingFromPairs pairs ho hc) k) [a,b] := by
  induction hd with
  | empty =>
    have hh : k = 0 := by omega
    subst k
    exact ⟨_,_,ReverseLedger.initial.table.topOrder,ReverseLedger.initial.table.bottomOrder,ht⟩
  | @step j s t r hs p q o hprev he hshape hpairs ih =>
    by_cases hkk : k = j + 1
    · subst k
      exact ⟨_,_,q.table.topOrder,q.table.bottomOrder,ht⟩
    · have hj' : j < 2 * n := by omega
      have htrace := decoded_replay_step ⟨j,hj'⟩ rfl ho hc he hpairs hp ht
      have hp' : p.pairs = pairs.filter (fun a => a.2 < j) := by
        rw [← p.pairs_before_step o,← hpairs,hp,List.filter_filter]
        congr 1
        funext a
        by_cases ha : a.2 < j
        · simp [ha,ha.trans (Nat.lt_succ_self _)]
        · simp [ha]
      exact ih hj'.le hp' htrace.2 (by omega)

theorem matchingOfReturnWalk_cliqueFree {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) :
    (crossingGraph (matchingOfReturnWalk w)).CliqueFree 3 := by
  let q := returnWalkLedger w
  have hd := returnWalkLedger_decodes w
  have hs := congrArg Subtype.val hd.shape
  have ha : q.table.top = [] := List.length_eq_zero_iff.mp (congrArg Prod.fst hs)
  have hb : q.table.bottom = [] := List.length_eq_zero_iff.mp (congrArg Prod.snd hs)
  have ht : CutTrace (activeWord (matchingOfReturnWalk w) (2 * n)) [q.table.top,q.table.bottom] := by
    rw [activeWord_initial,ha,hb]
    exact CutTrace.empty
  have hp : q.pairs = q.pairs.filter (fun a => a.2 < 2 * n) :=
    (List.filter_eq_self.mpr fun _ ha => decide_eq_true (q.right_lt ha)).symm
  apply (cliqueFree_iff_no_active_triple _).mpr
  intro k
  by_cases hk : k ≤ 2 * n
  · obtain ⟨a,b,ha,hb,htrace⟩ := decoded_replay hd (Nat.le_refl _) q.ordered
      (returnWalkLedger_cover w) hp ht k hk
    have h := htrace.reading.has 3
    intro htriple
    exact no_decreasing_three_in_two hb ha (by simpa [readRows] using h.mp htriple)
  · have hr : activeRights (matchingOfReturnWalk w) k = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro r hr
      have hr' := (mem_activeRights.mp hr).2
      have hbound := r.isLt
      omega
    simp only [activeWord,hr,List.map_nil]
    exact (show ¬MathToolbox.Knuth.HasDecreasing 3 ([] ++ []) from
      no_decreasing_three_in_two (by simp) (by simp))


private def tableauOfLedger {n j : ℕ} {m : Matching n} (p : ReverseLedger j)
    (h : CutTrace (activeWord m j) [p.table.top,p.table.bottom]) : TableauAt m j :=
  ⟨p.table.top,p.table.bottom,p.table.columns,p.table.topOrder,p.table.bottomOrder,h⟩

/-- Replay retains the actual consecutive shapes, in reverse order. The
result extends the supplied matching history down to the zero cut. -/
theorem decoded_history {n j : ℕ} {s : TwoRowShape} {route : ReverseRoute j s}
    {q : ReverseLedger j} (hd : Decodes route q) (hj : j ≤ 2 * n)
    {pairs : List (ℕ × ℕ)} (ho : ∀ e ∈ pairs, e.1 < e.2)
    (hc : List.Perm (pairLabels pairs) (List.range (2 * n)))
    (hp : q.pairs = pairs.filter (fun a => a.2 < j))
    (ht : CutTrace (activeWord (matchingFromPairs pairs ho hc) j) [q.table.top,q.table.bottom])
    (history : MatchingHistory (matchingFromPairs pairs ho hc) j (tableauOfLedger q ht)) :
    ∃ last : TableauAt (matchingFromPairs pairs ho hc) 0,
      ∃ full : MatchingHistory (matchingFromPairs pairs ho hc) 0 last,
        full.shapes = route.shapes.reverse ++ history.shapes.tail := by
  induction hd with
  | empty =>
    refine ⟨_,history,?_⟩
    exact history.shapes_head
  | @step j s t r hs p q o hprev he hshape hpairs ih =>
    have hj' : j < 2 * n := by omega
    let e : Fin (2 * n) := ⟨j,hj'⟩
    obtain ⟨hedge,htrace⟩ := decoded_replay_step e rfl ho hc he hpairs hp ht
    have hp' : p.pairs = pairs.filter (fun a => a.2 < j) := by
      rw [← p.pairs_before_step o,← hpairs,hp,List.filter_filter]
      congr 1
      funext a
      by_cases ha : a.2 < j
      · simp [ha,ha.trans (Nat.lt_succ_self _)]
      · simp [ha]
    have hstep : EndpointTableauStep e (tableauOfLedger q ht) (tableauOfLedger p htrace) := hedge
    have hbox : ShapeStep (tableauOfLedger q ht).shape (tableauOfLedger p htrace).shape := by
      change ShapeStep q.table.shape p.table.shape
      rw [hshape,hprev.shape]
      exact shapeStep_flip hs
    let earlier := MatchingHistory.advance history hstep hbox
    obtain ⟨last,full,hfull⟩ := ih hj'.le hp' htrace earlier
    refine ⟨last,full,hfull.trans ?_⟩
    change r.shapes.reverse ++ history.shapes = (t :: r.shapes).reverse ++ history.shapes.tail
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,history.shapes_head]
    have hh : (tableauOfLedger q ht).shape = t := hshape
    simp only [hh,List.tail_cons]


/-- For an actual return walk, its decoded matching has a full forward
history whose shape list is exactly the reverse of the decoded route's. -/
theorem matchingOfReturnWalk_history {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) :
    ∃ last : TableauAt (matchingOfReturnWalk w) 0,
      ∃ full : MatchingHistory (matchingOfReturnWalk w) 0 last,
        full.shapes = (returnWalkRoute w).shapes.reverse := by
  let q := returnWalkLedger w
  let m := matchingOfReturnWalk w
  have hd := returnWalkLedger_decodes w
  have hs := congrArg Subtype.val hd.shape
  have ha : q.table.top = [] := List.length_eq_zero_iff.mp (congrArg Prod.fst hs)
  have hb : q.table.bottom = [] := List.length_eq_zero_iff.mp (congrArg Prod.snd hs)
  have ht : CutTrace (activeWord m (2 * n)) [q.table.top,q.table.bottom] := by
    rw [activeWord_initial,ha,hb]
    exact CutTrace.empty
  have htable : initialTableau m = tableauOfLedger q ht := by
    generalize hh : tableauOfLedger q ht = t at *
    have ht₁ : t.top = [] := hh ▸ ha
    have ht₂ : t.bottom = [] := hh ▸ hb
    cases t
    cases ht₁
    cases ht₂
    rfl
  let h : MatchingHistory m (2 * n) (tableauOfLedger q ht) := htable ▸ MatchingHistory.initial
  have htail : h.shapes.tail = [] := by
    dsimp only [h]
    generalize hhtable : tableauOfLedger q ht = t at htable ⊢
    cases htable
    rfl
  have hp : q.pairs = q.pairs.filter (fun a => a.2 < 2 * n) :=
    (List.filter_eq_self.mpr fun _ he => decide_eq_true (q.right_lt he)).symm
  obtain ⟨last,full,hfull⟩ := decoded_history hd (Nat.le_refl _) q.ordered
    (returnWalkLedger_cover w) hp ht h
  refine ⟨last,full,?_⟩
  calc
    _ = (returnWalkRoute w).shapes.reverse ++ h.shapes.tail := hfull
    _ = _ := by rw [htail,List.append_nil]


/-- The canonical forward scan of the decoded matching has the same
ordered shape list as the route used during decoding. -/
theorem matchingOfReturnWalk_shapes {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) :
    (matchingFullHistory (matchingOfReturnWalk w) (matchingOfReturnWalk_cliqueFree w)).2.shapes =
      (returnWalkRoute w).shapes.reverse := by
  obtain ⟨_,h,hs⟩ := matchingOfReturnWalk_history w
  let g := matchingFullHistory (matchingOfReturnWalk w) (matchingOfReturnWalk_cliqueFree w)
  exact ((MatchingHistory.unique_shapes 0 (Nat.zero_le _) g.2 h).2).trans hs


/-- Decoding and then encoding recovers the very same lattice walk. -/
theorem encode_decode_walk {n : ℕ} (w : Walk 2 1 (2 * n) 2 1) :
    matchingReturnWalk (matchingOfReturnWalk w) (matchingOfReturnWalk_cliqueFree w) = w := by
  apply walkVertices_isInjective 2 1 (2 * n) 2 1
  rw [matchingReturnWalk_vertices,matchingOfReturnWalk_shapes]
  exact returnWalkRoute_vertices w


private def TableauAt.payload {n : ℕ} {m : Matching n} {c : ℕ} (t : TableauAt m c) : TwoRowTable :=
  ⟨t.top,t.bottom,t.columns,t.topOrder,t.bottomOrder⟩

private def rightPartner {n : ℕ} (m : Matching n) (j : Fin (2 * n)) : Option ℕ :=
  if m.val j < j then some (m.val j).val else none

/-- Reading a certified forward edge in reverse recovers its preceding
tableau and, at a right endpoint, the actual partner. -/
theorem EndpointTableauStep.decoder {n : ℕ} {m : Matching n} {j : Fin (2 * n)}
    {s : TableauAt m (j.val + 1)} {t : TableauAt m j.val} (h : EndpointTableauStep j s t) :
    reverseEdit j.val t.payload s.shape = some ([s.top,s.bottom],rightPartner m j) := by
  rcases h with ⟨hopen,i,hi⟩ | ⟨hclose,ht,hb⟩
  · rw [rightPartner,if_pos hopen]
    exact reverseEdit_of_insert (p := t.payload) (q := s.payload) (j := j.val) hi
  · have hs : s.payload.ValidAt (j.val + 1) := by
      constructor
      · have hn := s.trace.labels.nodup_iff.mp (activeWord_nodup m (j.val + 1))
        simpa [TableauAt.payload,TwoRowTable.labels] using hn
      · intro x hx
        apply activeWord_bound (m := m)
        exact s.trace.labels.mem_iff.mpr (by simpa [TableauAt.payload,TwoRowTable.labels] using hx)
    have hm : j.val ∈ activeWord m (j.val + 1) := by
      apply List.mem_map.mpr
      refine ⟨m.val j,?_,congrArg Fin.val (m.property.1 j)⟩
      rw [mem_activeRights,m.property.1 j]
      exact ⟨Nat.lt_succ_self _,hclose⟩
    have hj : j.val ∈ s.payload.labels := by
      simpa [TableauAt.payload,TwoRowTable.labels] using s.trace.labels.mem_iff.mp hm
    rw [rightPartner,if_neg (not_lt_of_ge hclose.le)]
    exact reverseEdit_of_restrict (p := t.payload) (q := s.payload) hs hj ht hb

private theorem histories_recover_partners {n : ℕ} {m m' : Matching n} (c : ℕ) (hc : c ≤ 2 * n) :
    ∀ {t : TableauAt m c} {u : TableauAt m' c}
      (h : MatchingHistory m c t) (g : MatchingHistory m' c u),
      t.payload = u.payload → h.shapes = g.shapes →
      ∀ j : Fin (2 * n), c ≤ j.val → rightPartner m j = rightPartner m' j := by
  refine Nat.decreasingInduction' (m := c) (n := 2 * n)
    (P := fun k => ∀ {t : TableauAt m k} {u : TableauAt m' k}
      (h : MatchingHistory m k t) (g : MatchingHistory m' k u),
      t.payload = u.payload → h.shapes = g.shapes →
      ∀ j : Fin (2 * n), k ≤ j.val → rightPartner m j = rightPartner m' j) ?_ hc ?_
  · intro k hk _ ih t u h g hrows hseq j hj
    obtain ⟨s,p,hp,hs⟩ := h.preceding hk
    obtain ⟨r,q,hq,hr⟩ := g.preceding hk
    rw [hs,hr,List.cons.injEq] at hseq
    have hshape : s.shape = r.shape := by
      have hp' := p.shapes_head
      have hq' := q.shapes_head
      have hhead := hseq.2
      rw [hp',hq',List.cons.injEq] at hhead
      exact hhead.1
    have h₁ := hp.decoder
    have h₂ := hq.decoder
    rw [hrows,hshape] at h₁
    have he := Option.some.inj (h₁.symm.trans h₂)
    by_cases hkj : k = j.val
    · have hh : (⟨k,hk⟩ : Fin (2 * n)) = j := Fin.ext hkj
      exact hh ▸ congrArg Prod.snd he
    · exact ih p q (TwoRowTable.ext_rows (congrArg Prod.fst he)) hseq.2 j (by omega)
  · intro _ _ _ _ _ _ j hj
    exact (Nat.not_le_of_lt j.isLt hj).elim

private theorem matching_eq_of_rightPartner {n : ℕ} {m m' : Matching n}
    (h : ∀ j, rightPartner m j = rightPartner m' j) : m = m' := by
  apply Subtype.ext
  funext j
  have hre (j : Fin (2 * n)) (hh : m.val j < j) : m.val j = m'.val j := by
    have he := h j
    rw [rightPartner,if_pos hh] at he
    by_cases ht : m'.val j < j
    · exact Fin.ext (Option.some.inj (he.trans (if_pos ht)))
    · simp [rightPartner,ht] at he
  rcases lt_or_gt_of_ne (m.property.2 j) with hl | hr
  · exact hre j hl
  · have hh : m.val (m.val j) < m.val j := by rw [m.property.1 j]; exact hr
    have he := hre (m.val j) hh
    rw [m.property.1 j] at he
    have he' := congrArg m'.val he
    simpa only [m'.property.1 (m.val j)] using he'.symm

/-- The ordered shape history determines every chord of the matching. -/
theorem matchingFullHistory_injective {n : ℕ} {m m' : Matching n}
    (hf : (crossingGraph m).CliqueFree 3) (hf' : (crossingGraph m').CliqueFree 3)
    (h : (matchingFullHistory m hf).2.shapes = (matchingFullHistory m' hf').2.shapes) :
    m = m' := by
  let a := matchingFullHistory m hf
  let b := matchingFullHistory m' hf'
  obtain ⟨ha,hb⟩ := finalTableau_empty a.1
  obtain ⟨hc,hd⟩ := finalTableau_empty b.1
  have hrows : a.1.payload = b.1.payload := by
    apply TwoRowTable.ext_rows
    change [a.1.top,a.1.bottom] = [b.1.top,b.1.bottom]
    rw [ha,hb,hc,hd]
  exact matching_eq_of_rightPartner fun j =>
    histories_recover_partners 0 (Nat.zero_le _) a.2 b.2 hrows h j (Nat.zero_le _)


private theorem shapePoint_injective : Function.Injective shapePoint :=
  fun _ _ h => twoRowEquiv.injective (Subtype.ext h)

noncomputable def matchingWalkEquiv (n : ℕ) :
    {m : Matching n // (crossingGraph m).CliqueFree 3} ≃ Walk 2 1 (2 * n) 2 1 where
  toFun m := matchingReturnWalk m.val m.property
  invFun w := ⟨matchingOfReturnWalk w,matchingOfReturnWalk_cliqueFree w⟩
  right_inv := encode_decode_walk
  left_inv m := by
    apply Subtype.ext
    apply matchingFullHistory_injective (matchingOfReturnWalk_cliqueFree _) m.property
    apply List.map_injective_iff.mpr shapePoint_injective
    rw [matchingOfReturnWalk_shapes,returnWalkRoute_vertices]
    exact matchingReturnWalk_vertices m.val m.property


end OMA.S_oeis_a194091

theorem OMA.solution : type_of% @OMA.S_oeis_a194091.main :=
  OMA.S_oeis_a194091.a194091_of_walk_equiv OMA.S_oeis_a194091.matchingWalkEquiv
