import Target

open scoped BigOperators

namespace AtanassovProduct

-- Atanassov, "Note on ϕ, ψ and σ-functions. Part 6" (2013), pp. 23–24.
private def bound (x : ℝ) : ℝ := x ^ 3 + x ^ 2 - x - 1

private theorem bound_pos {x : ℝ} (hx : 2 ≤ x) : 0 < bound x := by
  have h₁ : 0 < x - 1 := by linarith
  have h₂ : 0 < x + 1 := by linarith
  calc
    0 < (x - 1) * (x + 1) ^ 2 := mul_pos h₁ (pow_pos h₂ _)
    _ = bound x := by unfold bound; ring

private theorem bound_mul_lt {a b : ℝ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    bound (a * b) < bound a * bound b := by
  -- The quadratic terms of these lower bounds give a strict gap after multiplication.
  have lower (x : ℝ) (hx : 2 ≤ x) : x ^ 3 + x ^ 2 / 4 ≤ bound x := by
    have hx' : 0 ≤ 3 * x + 2 := by linarith
    unfold bound
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hx']
  have ha₀ : 0 ≤ a := by linarith
  have hb₀ : 0 ≤ b := by linarith
  have hmul := mul_le_mul (lower a ha) (lower b hb)
    (show 0 ≤ b ^ 3 + b ^ 2 / 4 by positivity) (bound_pos ha).le
  have hsum : 0 ≤ a + b - 4 := by linarith
  have hgap : 0 < (a * b) ^ 2 * ((a + b - 4) / 4 + 1 / 16) + a * b + 1 := by
    positivity
  calc
    bound (a * b) < (a ^ 3 + a ^ 2 / 4) * (b ^ 3 + b ^ 2 / 4) := by
      unfold bound
      nlinarith only [hgap]
    _ ≤ bound a * bound b := hmul

private def powerProduct (p k : ℕ) : ℝ :=
  ((p ^ (k - 1) * (p - 1) : ℕ) : ℝ) *
  ((p ^ (k - 1) * (p + 1) : ℕ) : ℝ) *
  ((∑ i ∈ Finset.range (k + 1), p ^ i : ℕ) : ℝ)

private theorem powerProduct_bound {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    bound (↑(p ^ k : ℕ)) ≤ powerProduct p k ∧
      (powerProduct p k = bound (↑(p ^ k : ℕ)) → k = 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  let x : ℝ := p
  let q : ℝ := x ^ j
  have hp₂ := hp.two_le
  have hx : 2 ≤ x := by
    dsimp [x]
    exact_mod_cast hp₂
  have hq : 1 ≤ q := one_le_pow₀ (by linarith)
  have hp₁ : 1 ≤ p := by omega
  have hpow : (↑(p ^ (j + 1) : ℕ) : ℝ) = x * q := by
    push_cast
    change x ^ (j + 1) = x * x ^ j
    rw [pow_succ']
  have hformula : powerProduct p (j + 1) = q ^ 2 * (x + 1) * (x ^ 2 * q - 1) := by
    unfold powerProduct
    push_cast [Nat.cast_sub hp₁]
    change q * (x - 1) * (q * (x + 1)) * (∑ i ∈ Finset.range (j + 1 + 1), x ^ i) = _
    calc
      _ = q ^ 2 * (x + 1) * ((∑ i ∈ Finset.range (j + 1 + 1), x ^ i) * (x - 1)) := by
        ring
      _ = _ := by
        rw [geom_sum_mul, show j + 1 + 1 = j + 2 by omega, pow_add]
        unfold q
        ring
  -- Factoring out q - 1 isolates the case where the exponent is one.
  have hdiff : powerProduct p (j + 1) - bound (x * q) =
      (q - 1) * (x ^ 2 * q ^ 2 - (x + 1) * q - 1) := by
    rw [hformula]
    unfold bound
    ring
  have hx₀ : 0 ≤ x := by linarith
  have hq₀ : 0 ≤ q := by linarith
  have hcoef : 0 < x ^ 2 * (q + 1) - (x + 1) := by
    nlinarith only [hx, mul_nonneg hx₀ (sub_nonneg.mpr hx), mul_nonneg (sq_nonneg x) hq₀]
  have hfactor : x ^ 2 * q ^ 2 - (x + 1) * q - 1 =
      (q - 1) * (x ^ 2 * (q + 1) - (x + 1)) + (x - 2) * (x + 1) := by ring
  have hnonneg : 0 ≤ (x - 2) * (x + 1) :=
    mul_nonneg (sub_nonneg.mpr hx) (by positivity)
  rw [hpow]
  constructor
  · apply sub_nonneg.mp
    rw [hdiff, hfactor]
    exact mul_nonneg (sub_nonneg.mpr hq)
      (add_nonneg (mul_nonneg (sub_nonneg.mpr hq) hcoef.le) hnonneg)
  · intro heq
    by_contra hj
    have hq' : 1 < q := one_lt_pow₀ (by linarith) (by omega)
    have hpos : 0 < x ^ 2 * q ^ 2 - (x + 1) * q - 1 := by
      rw [hfactor]
      exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hq') hcoef) hnonneg
    rw [heq, sub_self] at hdiff
    exact (mul_pos (sub_pos.mpr hq') hpos).ne' hdiff.symm

private theorem factorProducts_bound (s : Finset ℕ) (exponent : ℕ → ℕ) (hs : s.Nonempty)
    (hp : ∀ p ∈ s, p.Prime) (he : ∀ p ∈ s, 0 < exponent p) :
    let n := ∏ p ∈ s, p ^ exponent p
    let value := ∏ p ∈ s, powerProduct p (exponent p)
    2 ≤ n ∧ bound n ≤ value ∧ (value = bound n → n.Prime) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert p s hps ih =>
    have hprime := hp p (Finset.mem_insert_self p s)
    have hexp := he p (Finset.mem_insert_self p s)
    have hpower : 2 ≤ p ^ exponent p :=
      Nat.succ_le_of_lt (one_lt_pow₀ hprime.one_lt hexp.ne')
    obtain ⟨hle, heq⟩ := powerProduct_bound hprime hexp
    simp only [Finset.prod_insert hps]
    by_cases htail : s.Nonempty
    · obtain ⟨htwo, hbound, _⟩ := ih htail
        (fun q hq => hp q (Finset.mem_insert_of_mem hq))
        (fun q hq => he q (Finset.mem_insert_of_mem hq))
      have ha : (2 : ℝ) ≤ ↑(p ^ exponent p : ℕ) := by exact_mod_cast hpower
      have hb : (2 : ℝ) ≤ ↑(∏ q ∈ s, q ^ exponent q : ℕ) := by exact_mod_cast htwo
      rw [Nat.cast_mul]
      have hlt := (bound_mul_lt ha hb).trans_le
        (mul_le_mul hle hbound (bound_pos hb).le ((bound_pos ha).le.trans hle))
      refine ⟨?_, hlt.le, fun h => (hlt.ne h.symm).elim⟩
      exact hpower.trans (Nat.le_mul_of_pos_right _ (by omega))
    · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp htail
      subst hEmpty
      simp only [Finset.prod_empty, mul_one]
      exact ⟨hpower, hle, fun h => by simpa [heq h] using hprime⟩

private theorem factorProducts_eq {n : ℕ} (hn : n ≠ 0) :
    (n.totient : ℝ) *
      (↑(n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))) : ℝ) *
      (ArithmeticFunction.sigma 1 n : ℝ) =
      ∏ p ∈ n.primeFactors, powerProduct p (n.factorization p) := by
  rw [Nat.totient_eq_prod_factorization hn, Nat.prod_factorization_eq_prod_primeFactors,
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp only [mul_one, Nat.cast_prod, ← Finset.prod_mul_distrib, powerProduct]

theorem _root_.wishpool_solution : wishpool_target_prop := by
  intro n hn
  change (n.totient : ℝ) *
      (↑(n.primeFactors.prod (fun p => p ^ (n.factorization p - 1) * (p + 1))) : ℝ) *
      (ArithmeticFunction.sigma 1 n : ℝ) = bound n ↔ n.Prime
  have hn₀ : n ≠ 0 := by omega
  rw [factorProducts_eq hn₀]
  constructor
  · intro heq
    have hs : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    have hfac (p : ℕ) (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    obtain ⟨_, _, hprime⟩ :=
      factorProducts_bound n.primeFactors n.factorization hs
        (fun _ hp => Nat.prime_of_mem_primeFactors hp) hfac
    rw [← Nat.prod_primeFactors_pow_factorization hn₀] at hprime
    exact hprime heq
  · intro hp
    rw [hp.primeFactors, Finset.prod_singleton, hp.factorization_self]
    have hn₁ : 1 ≤ n := by omega
    unfold powerProduct bound
    simp only [Nat.reduceAdd, Nat.reduceSub, pow_zero, one_mul, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_one]
    push_cast [Nat.cast_sub hn₁]
    ring

end AtanassovProduct
