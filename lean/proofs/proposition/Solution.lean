import Mathlib
import Target

/-!
Write `P` for `byrapuramPell` and `S` for `byrapuramPellPartialSum`.

* `P (m + n + 1) = P (m + 1) P (n + 1) + P m P n`, consecutive terms are coprime, and
  `gcd (P m) (P n) = P (gcd m n)`. The gcd argument follows the proof of Mathlib's `Nat.fib_gcd`.
* `2 S n + 1 = P n + P (n + 1)` and `P (n + 1) ^ 2 - 2 P (n + 1) P n - P n ^ 2 = (-1) ^ n`.
  With `x = P m` and `y = P (m + 1)` these give closed forms. For even `m`,
  `S (2m+1) = (x + y) ^ 2` and `S (2m+2) = (x + y) (P (m + 2) + y)`. For odd `m`,
  `S (2m+1) = 2 y ^ 2` and `S (2m+2) = 2 y P (m + 2)`.
* `P a + P (a + 1)` is odd, `P j` is even exactly for even `j`, and for odd `j` the number `P j` is
  coprime to `P a + P (a + 1)`. So `j = 1` is the only index with `P j` dividing `S (4k+1)` or
  `S (4k+2)`.
* If `P j` divides `2 P a P b`, it divides `2 P (gcd j a) P (gcd j b)`, and `2 P a P b < P j`
  whenever `a, b ≥ 1`, `a + b ≤ j` and `j ≥ 3`. This bounds `j` for `S (4k-1) = 2 P (2k) ^ 2` and
  `S (4k) = 2 P (2k) P (2k+1)`.
-/

theorem PellProof.step (n : ℕ) :
    byrapuramPell (n + 2) = 2 * byrapuramPell (n + 1) + byrapuramPell n := rfl

theorem PellProof.pos_succ (n : ℕ) : 0 < byrapuramPell (n + 1) := by
  induction n with
  | zero => show 0 < 1; omega
  | succ n ih =>
    show 0 < byrapuramPell (n + 2)
    rw [PellProof.step]
    omega

theorem PellProof.lt_succ (n : ℕ) : byrapuramPell n < byrapuramPell (n + 1) := by
  cases n with
  | zero => show 0 < 1; omega
  | succ n =>
    show byrapuramPell (n + 1) < byrapuramPell (n + 2)
    rw [PellProof.step]
    have := PellProof.pos_succ n
    omega

theorem PellProof.strictMono : StrictMono byrapuramPell :=
  strictMono_nat_of_lt_succ PellProof.lt_succ

theorem PellProof.add_eq (m n : ℕ) :
    byrapuramPell (m + n + 1) =
      byrapuramPell (m + 1) * byrapuramPell (n + 1) + byrapuramPell m * byrapuramPell n := by
  induction n generalizing m with
  | zero =>
    show byrapuramPell (m + 1) = byrapuramPell (m + 1) * 1 + byrapuramPell m * 0
    ring
  | succ n ih =>
    rw [show m + (n + 1) + 1 = m + 1 + n + 1 by omega, ih (m + 1)]
    show byrapuramPell (m + 2) * byrapuramPell (n + 1) + byrapuramPell (m + 1) * byrapuramPell n =
      byrapuramPell (m + 1) * byrapuramPell (n + 2) + byrapuramPell m * byrapuramPell (n + 1)
    rw [PellProof.step, PellProof.step]
    ring

theorem PellProof.coprime_succ (n : ℕ) :
    Nat.Coprime (byrapuramPell n) (byrapuramPell (n + 1)) := by
  induction n with
  | zero => exact Nat.coprime_one_right _
  | succ n ih =>
    show Nat.gcd (byrapuramPell (n + 1)) (byrapuramPell (n + 2)) = 1
    rw [PellProof.step, Nat.gcd_mul_right_add_right]
    exact ih.symm

theorem PellProof.gcd_add_self (m n : ℕ) :
    Nat.gcd (byrapuramPell m) (byrapuramPell (n + m)) =
      Nat.gcd (byrapuramPell m) (byrapuramPell n) := by
  cases m with
  | zero => simp
  | succ m =>
    rw [show n + (m + 1) = n + m + 1 by omega, PellProof.add_eq n m,
      Nat.gcd_mul_right_add_right,
      Nat.Coprime.gcd_mul_right_cancel_right _ (PellProof.coprime_succ m)]

theorem PellProof.gcd_add_mul_self (m n k : ℕ) :
    Nat.gcd (byrapuramPell m) (byrapuramPell (n + k * m)) =
      Nat.gcd (byrapuramPell m) (byrapuramPell n) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← ih, add_mul, ← add_assoc, one_mul, PellProof.gcd_add_self]

theorem PellProof.gcd_eq (m n : ℕ) :
    byrapuramPell (Nat.gcd m n) = Nat.gcd (byrapuramPell m) (byrapuramPell n) := by
  induction m, n using Nat.gcd.induction with
  | H0 n => simp [show byrapuramPell 0 = 0 from rfl]
  | H1 m n _ h' =>
    rw [← Nat.gcd_rec m n] at h'
    conv_rhs => rw [← Nat.mod_add_div' n m]
    rwa [PellProof.gcd_add_mul_self m (n % m) (n / m), Nat.gcd_comm (byrapuramPell m) _]

theorem PellProof.dvd_of_dvd {m n : ℕ} (h : m ∣ n) : byrapuramPell m ∣ byrapuramPell n := by
  have e := PellProof.gcd_eq m n
  rw [Nat.gcd_eq_left h] at e
  rw [e]
  exact Nat.gcd_dvd_right _ _

theorem PellProof.mod_two_aux (n : ℕ) :
    byrapuramPell n % 2 = n % 2 ∧ byrapuramPell (n + 1) % 2 = (n + 1) % 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := ih.1
    show byrapuramPell (n + 2) % 2 = (n + 2) % 2
    rw [PellProof.step]
    omega

theorem PellProof.cassini (n : ℕ) :
    (byrapuramPell (n + 1) : ℤ) ^ 2 - 2 * byrapuramPell (n + 1) * byrapuramPell n
      - (byrapuramPell n : ℤ) ^ 2 = (-1) ^ n := by
  induction n with
  | zero => norm_num [show byrapuramPell 1 = 1 from rfl, show byrapuramPell 0 = 0 from rfl]
  | succ n ih =>
    rw [show n + 1 + 1 = n + 2 from rfl, PellProof.step]
    push_cast
    linear_combination (-1 : ℤ) * ih

theorem PellProof.cassini_even {m : ℕ} (hm : Even m) :
    byrapuramPell (m + 1) * byrapuramPell (m + 1) =
      2 * byrapuramPell (m + 1) * byrapuramPell m + byrapuramPell m * byrapuramPell m + 1 := by
  have h := PellProof.cassini m
  rw [hm.neg_one_pow] at h
  zify
  linear_combination h

theorem PellProof.cassini_odd {m : ℕ} (hm : Odd m) :
    byrapuramPell (m + 1) * byrapuramPell (m + 1) + 1 =
      2 * byrapuramPell (m + 1) * byrapuramPell m + byrapuramPell m * byrapuramPell m := by
  have h := PellProof.cassini m
  rw [hm.neg_one_pow] at h
  zify
  linear_combination h

theorem PellProof.sum_eq (n : ℕ) :
    2 * byrapuramPellPartialSum n + 1 = byrapuramPell n + byrapuramPell (n + 1) := by
  induction n with
  | zero =>
    simp [byrapuramPellPartialSum, show byrapuramPell 0 = 0 from rfl,
      show byrapuramPell 1 = 1 from rfl]
  | succ n ih =>
    unfold byrapuramPellPartialSum at *
    rw [Finset.sum_range_succ]
    show 2 * (_ + byrapuramPell (n + 1)) + 1 = byrapuramPell (n + 1) + byrapuramPell (n + 2)
    rw [PellProof.step]
    omega

theorem PellProof.double (m : ℕ) :
    byrapuramPell (2 * m + 1) =
        byrapuramPell (m + 1) * byrapuramPell (m + 1) + byrapuramPell m * byrapuramPell m ∧
      byrapuramPell (2 * m + 2) =
        2 * byrapuramPell (m + 1) * (byrapuramPell (m + 1) + byrapuramPell m) := by
  have h1 := PellProof.add_eq m m
  have h2 := PellProof.add_eq (m + 1) m
  rw [show m + m + 1 = 2 * m + 1 by omega] at h1
  rw [show m + 1 + m + 1 = 2 * m + 2 by omega] at h2
  refine ⟨h1, ?_⟩
  rw [h2]
  show byrapuramPell (m + 2) * byrapuramPell (m + 1) + byrapuramPell (m + 1) * byrapuramPell m = _
  rw [PellProof.step]
  ring

theorem PellProof.sum_odd_index (m : ℕ) :
    2 * byrapuramPellPartialSum (2 * m + 1) + 1 =
      byrapuramPell (m + 1) * byrapuramPell (m + 1) + byrapuramPell m * byrapuramPell m
        + 2 * byrapuramPell (m + 1) * (byrapuramPell (m + 1) + byrapuramPell m) := by
  have h := PellProof.sum_eq (2 * m + 1)
  have hd := PellProof.double m
  have e : byrapuramPell (2 * m + 1 + 1) = byrapuramPell (2 * m + 2) := rfl
  rw [e, hd.1, hd.2] at h
  exact h

theorem PellProof.sum_even_index (m : ℕ) :
    2 * byrapuramPellPartialSum (2 * m + 2) + 1 =
      3 * (2 * byrapuramPell (m + 1) * (byrapuramPell (m + 1) + byrapuramPell m))
        + (byrapuramPell (m + 1) * byrapuramPell (m + 1) + byrapuramPell m * byrapuramPell m) := by
  have h := PellProof.sum_eq (2 * m + 2)
  have hd := PellProof.double m
  have e : byrapuramPell (2 * m + 2 + 1) =
      2 * byrapuramPell (2 * m + 2) + byrapuramPell (2 * m + 1) := PellProof.step (2 * m + 1)
  rw [e, hd.1, hd.2] at h
  rw [h]
  ring

theorem PellProof.sum_even_one {m : ℕ} (hm : Even m) :
    byrapuramPellPartialSum (2 * m + 1) =
      (byrapuramPell (m + 1) + byrapuramPell m) * (byrapuramPell (m + 1) + byrapuramPell m) := by
  have h := PellProof.sum_odd_index m
  have hc := PellProof.cassini_even hm
  nlinarith [h, hc]

theorem PellProof.sum_even_two {m : ℕ} (hm : Even m) :
    byrapuramPellPartialSum (2 * m + 2) =
      (byrapuramPell (m + 1) + byrapuramPell m) * (byrapuramPell (m + 2) + byrapuramPell (m + 1)) := by
  have h := PellProof.sum_even_index m
  have hc := PellProof.cassini_even hm
  rw [PellProof.step]
  nlinarith [h, hc]

theorem PellProof.sum_odd_one {m : ℕ} (hm : Odd m) :
    byrapuramPellPartialSum (2 * m + 1) = 2 * byrapuramPell (m + 1) * byrapuramPell (m + 1) := by
  have h := PellProof.sum_odd_index m
  have hc := PellProof.cassini_odd hm
  nlinarith [h, hc]

theorem PellProof.sum_odd_two {m : ℕ} (hm : Odd m) :
    byrapuramPellPartialSum (2 * m + 2) = 2 * byrapuramPell (m + 1) * byrapuramPell (m + 2) := by
  have h := PellProof.sum_even_index m
  have hc := PellProof.cassini_odd hm
  rw [PellProof.step]
  nlinarith [h, hc]

theorem PellProof.coprime_H {j : ℕ} (hj : j % 2 = 1) (a : ℕ) :
    Nat.Coprime (byrapuramPell j) (byrapuramPell (a + 1) + byrapuramPell a) := by
  have hHdvd : byrapuramPell (a + 1) + byrapuramPell a ∣ byrapuramPell (2 * a + 2) := by
    rw [(PellProof.double a).2]
    exact dvd_mul_left _ _
  have hj2 : Nat.Coprime 2 j := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have hg : Nat.gcd j (2 * a + 2) ∣ a + 1 := by
    have h1 : Nat.Coprime (Nat.gcd j (2 * a + 2)) 2 :=
      Nat.Coprime.coprime_dvd_left (Nat.gcd_dvd_left _ _) hj2.symm
    have h2 : Nat.gcd j (2 * a + 2) ∣ 2 * (a + 1) := by
      rw [show 2 * (a + 1) = 2 * a + 2 by ring]
      exact Nat.gcd_dvd_right _ _
    exact h1.dvd_of_dvd_mul_left h2
  have hd1 : Nat.gcd (byrapuramPell j) (byrapuramPell (a + 1) + byrapuramPell a) ∣
      byrapuramPell (a + 1) := by
    have h3 : Nat.gcd (byrapuramPell j) (byrapuramPell (a + 1) + byrapuramPell a) ∣
        byrapuramPell (Nat.gcd j (2 * a + 2)) := by
      rw [PellProof.gcd_eq]
      exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right _ _).trans hHdvd)
    exact h3.trans (PellProof.dvd_of_dvd hg)
  have hd2 : Nat.gcd (byrapuramPell j) (byrapuramPell (a + 1) + byrapuramPell a) ∣
      byrapuramPell a :=
    (Nat.dvd_add_right hd1).mp (Nat.gcd_dvd_right _ _)
  have h4 : Nat.gcd (byrapuramPell j) (byrapuramPell (a + 1) + byrapuramPell a) ∣
      Nat.gcd (byrapuramPell a) (byrapuramPell (a + 1)) := Nat.dvd_gcd hd2 hd1
  rw [Nat.Coprime.gcd_eq_one (PellProof.coprime_succ a)] at h4
  exact Nat.dvd_one.mp h4

theorem PellProof.two_mul_lt {a b j : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ j)
    (hj3 : 3 ≤ j) : 2 * byrapuramPell a * byrapuramPell b < byrapuramPell j := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  rcases Nat.eq_zero_or_pos (a + b) with h0 | h0
  · have ha0 : a = 0 := by omega
    have hb0 : b = 0 := by omega
    subst ha0 hb0
    show 2 * 1 * 1 < byrapuramPell j
    have h3 : byrapuramPell 3 ≤ byrapuramPell j := PellProof.strictMono.monotone hj3
    have h5 : byrapuramPell 3 = 5 := rfl
    omega
  · have hadd := PellProof.add_eq a b
    have hs : byrapuramPell (a + b + 2) = 2 * byrapuramPell (a + b + 1) + byrapuramPell (a + b) :=
      PellProof.step (a + b)
    have hmono : byrapuramPell (a + b + 2) ≤ byrapuramPell j :=
      PellProof.strictMono.monotone (by omega)
    obtain ⟨c, hc⟩ : ∃ c, a + b = c + 1 := ⟨a + b - 1, by omega⟩
    have hpos : 0 < byrapuramPell (a + b) := by
      rw [hc]
      exact PellProof.pos_succ c
    linarith [hadd, hs, hmono, hpos, Nat.zero_le (byrapuramPell a * byrapuramPell b)]

theorem PellProof.bound {j a b : ℕ} (hj3 : 3 ≤ j) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ j)
    (h : byrapuramPell j ∣ 2 * byrapuramPell a * byrapuramPell b) : False := by
  have hlt := PellProof.two_mul_lt ha hb hab hj3
  have h1 : 0 < byrapuramPell a := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    exact PellProof.pos_succ a'
  have h2 : 0 < byrapuramPell b := by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    exact PellProof.pos_succ b'
  have hpos : 0 < 2 * byrapuramPell a * byrapuramPell b :=
    Nat.mul_pos (Nat.mul_pos (by norm_num) h1) h2
  exact absurd (Nat.le_of_dvd hpos h) (not_le.mpr hlt)

theorem PellProof.dvd_reduce {j a b : ℕ}
    (h : byrapuramPell j ∣ 2 * byrapuramPell a * byrapuramPell b) :
    byrapuramPell j ∣ 2 * byrapuramPell (Nat.gcd j a) * byrapuramPell (Nat.gcd j b) := by
  rw [PellProof.gcd_eq, PellProof.gcd_eq]
  have h1 : Nat.gcd (byrapuramPell j) (2 * byrapuramPell a * byrapuramPell b) = byrapuramPell j :=
    Nat.gcd_eq_left h
  have h2 : Nat.gcd (byrapuramPell j) (2 * byrapuramPell a * byrapuramPell b) ∣
      Nat.gcd (byrapuramPell j) (2 * byrapuramPell a) *
        Nat.gcd (byrapuramPell j) (byrapuramPell b) := by
    exact gcd_mul_dvd_mul_gcd (byrapuramPell j) (2 * byrapuramPell a) (byrapuramPell b)
  have h3 : Nat.gcd (byrapuramPell j) (2 * byrapuramPell a) ∣
      Nat.gcd (byrapuramPell j) 2 * Nat.gcd (byrapuramPell j) (byrapuramPell a) := by
    exact gcd_mul_dvd_mul_gcd (byrapuramPell j) 2 (byrapuramPell a)
  have h4 : Nat.gcd (byrapuramPell j) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  rw [h1] at h2
  exact h2.trans (mul_dvd_mul_right (h3.trans (mul_dvd_mul_right h4 _)) _)

theorem PellProof.le_one_of_dvd_odd {x y j : ℕ} (hj : 1 ≤ j)
    (h : byrapuramPell j ∣
      (byrapuramPell (x + 1) + byrapuramPell x) * (byrapuramPell (y + 1) + byrapuramPell y)) :
    j ≤ 1 := by
  by_contra hj1
  have hj2 : 2 ≤ j := by omega
  rcases Nat.even_or_odd j with he | ho
  · have hje : j % 2 = 0 := Nat.even_iff.mp he
    have hPj := (PellProof.mod_two_aux j).1
    have h2 : 2 ∣ byrapuramPell j := by omega
    have hx1 := (PellProof.mod_two_aux x).1
    have hx2 := (PellProof.mod_two_aux x).2
    have hy1 := (PellProof.mod_two_aux y).1
    have hy2 := (PellProof.mod_two_aux y).2
    have hA : (byrapuramPell (x + 1) + byrapuramPell x) % 2 = 1 := by omega
    have hB : (byrapuramPell (y + 1) + byrapuramPell y) % 2 = 1 := by omega
    have h2' := h2.trans h
    rcases (Nat.Prime.dvd_mul Nat.prime_two).mp h2' with h3 | h3 <;> omega
  · have hjo : j % 2 = 1 := Nat.odd_iff.mp ho
    have hc := (PellProof.coprime_H hjo x).mul_right (PellProof.coprime_H hjo y)
    have h1 := hc.eq_one_of_dvd h
    have hP2 : byrapuramPell 2 ≤ byrapuramPell j := PellProof.strictMono.monotone hj2
    have h22 : byrapuramPell 2 = 2 := rfl
    omega

theorem PellProof.isGreatest_of {S a : ℕ} (h1 : 1 ≤ a) (h2 : byrapuramPell a ∣ S)
    (h3 : ∀ j, 1 ≤ j → byrapuramPell j ∣ S → j ≤ a) :
    IsGreatest {j : ℕ | 1 ≤ j ∧ byrapuramPell j ∣ S} a := by
  refine ⟨⟨h1, h2⟩, ?_⟩
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  exact h3 j hj1 hj2

theorem wishpool_solution : wishpool_target_prop := by
  have one : byrapuramPell 1 = 1 := rfl
  refine ⟨fun k => ?_, fun k => ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [show 4 * k + 1 = 2 * (2 * k) + 1 by omega, PellProof.sum_even_one (even_two_mul k)]
    refine PellProof.isGreatest_of le_rfl (by rw [one]; exact one_dvd _) fun j hj h => ?_
    exact PellProof.le_one_of_dvd_odd hj h
  · rw [show 4 * k + 2 = 2 * (2 * k) + 2 by omega, PellProof.sum_even_two (even_two_mul k)]
    refine PellProof.isGreatest_of le_rfl (by rw [one]; exact one_dvd _) fun j hj h => ?_
    exact PellProof.le_one_of_dvd_odd (x := 2 * k) (y := 2 * k + 1) hj h
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (k + 1) - 1 = 2 * (2 * k + 1) + 1 by omega,
      PellProof.sum_odd_one (odd_two_mul_add_one k), show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    refine PellProof.isGreatest_of (by omega) (dvd_mul_left _ _) fun j hj h => ?_
    by_contra hlt
    have hr := PellProof.dvd_reduce h
    have hg1 : 1 ≤ Nat.gcd j (2 * k + 1 + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hgle : Nat.gcd j (2 * k + 1 + 1) ≤ 2 * k + 1 + 1 := Nat.gcd_le_right _ (by omega)
    obtain ⟨t, ht⟩ := Nat.gcd_dvd_left j (2 * k + 1 + 1)
    have h2g : 2 * Nat.gcd j (2 * k + 1 + 1) ≤ j := by
      rcases Nat.lt_or_ge t 2 with h2 | h2
      · interval_cases t <;> omega
      · nlinarith [ht, h2, Nat.zero_le (Nat.gcd j (2 * k + 1 + 1))]
    exact PellProof.bound (by omega) hg1 hg1 (by omega) hr
  · obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [show 4 * (k + 1) = 2 * (2 * k + 1) + 2 by ring,
      PellProof.sum_odd_two (odd_two_mul_add_one k), show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
    refine PellProof.isGreatest_of (by omega) (dvd_mul_left _ _) fun j hj h => ?_
    by_contra hlt
    have hr := PellProof.dvd_reduce h
    have hg1 : 1 ≤ Nat.gcd j (2 * k + 1 + 1) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg2 : 1 ≤ Nat.gcd j (2 * k + 1 + 2) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hg1le : Nat.gcd j (2 * k + 1 + 1) ≤ 2 * k + 1 + 1 := Nat.gcd_le_right _ (by omega)
    have hg2le : Nat.gcd j (2 * k + 1 + 2) ≤ 2 * k + 1 + 2 := Nat.gcd_le_right _ (by omega)
    have hco : Nat.Coprime (Nat.gcd j (2 * k + 1 + 1)) (Nat.gcd j (2 * k + 1 + 2)) := by
      have d1 : Nat.gcd (Nat.gcd j (2 * k + 1 + 1)) (Nat.gcd j (2 * k + 1 + 2)) ∣ 2 * k + 1 + 1 :=
        (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right j (2 * k + 1 + 1))
      have d2 : Nat.gcd (Nat.gcd j (2 * k + 1 + 1)) (Nat.gcd j (2 * k + 1 + 2)) ∣
          2 * k + 1 + 1 + 1 :=
        (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right j (2 * k + 1 + 2))
      exact Nat.dvd_one.mp ((Nat.dvd_add_right d1).mp d2)
    have hmul : Nat.gcd j (2 * k + 1 + 1) * Nat.gcd j (2 * k + 1 + 2) ∣ j :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hco (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
    have hmle := Nat.le_of_dvd (by omega) hmul
    have hsum : Nat.gcd j (2 * k + 1 + 1) + Nat.gcd j (2 * k + 1 + 2) ≤ j := by
      rcases Nat.lt_or_ge (Nat.gcd j (2 * k + 1 + 1)) 2 with h1 | h1
      · omega
      · rcases Nat.lt_or_ge (Nat.gcd j (2 * k + 1 + 2)) 2 with h2 | h2
        · omega
        · nlinarith [h1, h2, hmle]
    exact PellProof.bound (by omega) hg1 hg2 hsum hr
