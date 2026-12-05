import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24838

theorem pred_mod_eq_sub_one_iff {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (k - 1) % n = n - 1 ↔ n ∣ k := by
  constructor
  · intro h
    have hdiv := Nat.div_add_mod (k - 1) n
    refine ⟨(k - 1) / n + 1, ?_⟩
    rw [Nat.mul_succ]
    omega
  · rintro ⟨m, rfl⟩
    cases m with
    | zero => simp at hk
    | succ m' =>
      have h1 : n * (m' + 1) - 1 = (n - 1) + n * m' := by
        rw [Nat.mul_succ]
        omega
      rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem mul_sub_one_div {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n * m - 1) / n = m - 1 := by
  cases m with
  | zero => omega
  | succ m' =>
    have h1 : n * (m' + 1) - 1 = (n - 1) + n * m' := by
      rw [Nat.mul_succ]
      omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]
    omega

theorem div_pow_succ_mul_sub_one {n m a : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n * m - 1) / n ^ (a + 1) = (m - 1) / n ^ a := by
  rw [pow_succ', ← Nat.div_div_eq_div_mul, mul_sub_one_div hn hm]

theorem main_aux (n : ℕ) (hn : 1 ≤ n) :
    ∀ r k : ℕ, 1 ≤ k →
      ((∀ a : ℕ, a < r → ((k - 1) / n ^ a) % n = n - 1) ↔ n ^ r ∣ k) := by
  intro r
  induction r with
  | zero =>
    intro k _
    constructor
    · intro _
      simp
    · intro _ a ha
      exact absurd ha (Nat.not_lt_zero a)
  | succ r ih =>
    intro k hk
    constructor
    · intro h
      have h0 : (k - 1) % n = n - 1 := by
        simpa using h 0 (Nat.zero_lt_succ r)
      obtain ⟨m, rfl⟩ := (pred_mod_eq_sub_one_iff hn hk).mp h0
      have hm : 1 ≤ m := by
        rcases m with _ | m
        · simp at hk
        · omega
      have hrem : ∀ a : ℕ, a < r → ((m - 1) / n ^ a) % n = n - 1 := by
        intro a ha
        have hstep := h (a + 1) (Nat.succ_lt_succ ha)
        rwa [div_pow_succ_mul_sub_one hn hm] at hstep
      have hdvd : n ^ r ∣ m := (ih m hm).mp hrem
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left n hdvd
    · intro hdvd
      have hdvd1 : n ∣ k := dvd_trans (by rw [pow_succ']; exact Nat.dvd_mul_right n (n ^ r)) hdvd
      obtain ⟨m, rfl⟩ := hdvd1
      have hm : 1 ≤ m := by
        rcases m with _ | m
        · simp at hk
        · omega
      have hdvd_m : n ^ r ∣ m := by
        rw [pow_succ'] at hdvd
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < n)).mp hdvd
      have hrem : ∀ a : ℕ, a < r → ((m - 1) / n ^ a) % n = n - 1 := (ih m hm).mpr hdvd_m
      intro a ha
      cases a with
      | zero =>
        simpa using (pred_mod_eq_sub_one_iff hn hk).mpr ⟨m, rfl⟩
      | succ a' =>
        rw [div_pow_succ_mul_sub_one hn hm]
        exact hrem a' (Nat.lt_of_succ_lt_succ ha)

end PEqualNP.Outside.L_lib_24838

theorem PEqualNP.Outside.L_lib_24838 :
    (∀ n r k : ℕ, 1 ≤ n → 1 ≤ k →
  ((∀ a : ℕ, a < r → ((k - 1) / n ^ a) % n = n - 1) ↔ n ^ r ∣ k)) :=
  fun n r k hn hk => PEqualNP.Outside.L_lib_24838.main_aux n hn r k hk
