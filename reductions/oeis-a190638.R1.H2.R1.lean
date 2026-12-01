import OMAReductions.R_oeis_a190638_R1

-- Reduction oeis-a190638.R1.H2.R1 of step oeis-a190638.R1.H2
-- Credit: @lefttosolver

namespace OMA.R_oeis_a190638_R1_H2_R1

open OMA.S_oeis_a190638
open OMA.R_oeis_a190638_R1 (cast_mod_dvd key)

/-- The defining remainder difference supplies a modular minus-one power at
every divisor of 2n-1. -/
theorem minus_one_at_factor {n p : ℕ} (hn : 2 ≤ n) (ht : isTerm n)
    (hpq : p ∣ 2 * n - 1) :
    (2 : ZMod p) ^ (n * (2 * n - 1)) = -1 := by
  let q := 2 * n - 1
  let B := n * q
  let x := (2 ^ (B - 1) - 1) % B
  let y := (q ^ (B - 1) - 1) % B
  change (2 : ZMod p) ^ B = -1
  obtain ⟨_, _, _, hdiff⟩ := ht
  change y - x = n at hdiff
  have hB : 2 ≤ B := by
    have hq : 1 ≤ q := by dsimp [q]; omega
    calc
      2 ≤ n := hn
      _ = n * 1 := (Nat.mul_one n).symm
      _ ≤ n * q := Nat.mul_le_mul_left n hq
  have hpB : p ∣ B := dvd_mul_of_dvd_right hpq n
  have hq0 : (q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff q p).mpr hpq
  have hx : (x : ZMod p) = (2 : ZMod p) ^ (B - 1) - 1 := by
    dsimp [x]
    rw [cast_mod_dvd hpB _, Nat.cast_sub (Nat.one_le_pow _ _ (by decide : 0 < 2)),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hy : (y : ZMod p) = -1 := by
    dsimp [y]
    rw [cast_mod_dvd hpB _, Nat.cast_sub (Nat.one_le_pow _ _ (by dsimp [q]; omega)),
      Nat.cast_pow, Nat.cast_one, hq0, zero_pow (by omega : B - 1 ≠ 0), zero_sub]
  have hs : (2 : ZMod p) ^ (B - 1) - 1 + (n : ZMod p) = -1 := by
    have hh := congrArg (fun a : ℕ => (a : ZMod p)) (show x + n = y by omega)
    simpa only [Nat.cast_add, hx, hy] using hh
  have hn' : (2 : ZMod p) * (n : ZMod p) = 1 := by
    have hh : (((2 * n - 1 : ℕ) : ZMod p)) = 0 := hq0
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hh
    exact sub_eq_zero.mp hh
  calc
    (2 : ZMod p) ^ B = (2 : ZMod p) ^ (B - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ B)]
    _ = -1 := by linear_combination 2 * hs - hn'

private lemma force_three {p B : ℕ} (hp : p.Prime) (hB : 0 < B)
    (hc : B.Coprime (p - 1)) (h : (2 : ZMod p) ^ B = -1) : p = 3 := by
  let : Fact p.Prime := ⟨hp⟩
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro he
    rw [he, zero_pow hB.ne'] at h
    exact (neg_ne_zero.mpr one_ne_zero) h.symm
  have hd : orderOf (2 : ZMod p) ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one htwo
  have ha : (orderOf (2 : ZMod p)).Coprime B := hc.symm.coprime_dvd_left hd
  have hdB : orderOf (2 : ZMod p) ∣ B * 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [pow_mul, h]
    ring
  have htwoPow : (2 : ZMod p) ^ 2 = 1 :=
    (orderOf_dvd_iff_pow_eq_one).mp (ha.dvd_mul_left.mp hdB)
  have hc3 : ((3 : ℕ) : ZMod p) = 0 := by
    push_cast
    linear_combination htwoPow
  exact (Nat.dvd_prime_two_le Nat.prime_three hp.two_le).mp
    ((ZMod.natCast_eq_zero_iff 3 p).mp hc3)

private lemma force_three_at_minFac {n : ℕ} (hn : 2 ≤ n) (ht : isTerm n)
    (hcop : n.Coprime ((2 * n - 1).minFac - 1)) :
    (2 * n - 1).minFac = 3 := by
  let q := 2 * n - 1
  let p := q.minFac
  have hq : 1 < q := by dsimp [q]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
  have hp2 := hp.two_le
  have hqc : q.Coprime (p - 1) :=
    Nat.coprime_of_lt_minFac (by omega) (by change p - 1 < p; omega)
  exact force_three hp (Nat.mul_pos (by omega) (by omega))
    (Nat.coprime_mul_iff_left.mpr ⟨hcop, hqc⟩)
    (minus_one_at_factor hn ht (Nat.minFac_dvd q))

/-- For a term outside the class 2 mod 3, n has a prime divisor below every
prime divisor of 2n-1. -/
theorem smaller_factor {n : ℕ} (hn : 2 ≤ n) (ht : isTerm n) (h3 : n % 3 ≠ 2) :
    n.minFac < (2 * n - 1).minFac := by
  let q := 2 * n - 1
  let p := q.minFac
  have hq : 1 < q := by dsimp [q]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
  have hp2 := hp.two_le
  by_contra hb
  change ¬ n.minFac < p at hb
  have hnC : n.Coprime (p - 1) :=
    Nat.coprime_of_lt_minFac (by omega) (by omega)
  have hp3 : p = 3 := force_three_at_minFac hn ht hnC
  have hd : 3 ∣ q := hp3 ▸ Nat.minFac_dvd q
  have hm := Nat.mod_eq_zero_of_dvd hd
  dsimp [q] at hm
  omega

/-- Prime terms satisfy the conjectured modulo-three restriction. -/
theorem prime_member_mod_three {n : ℕ} (hn : n.Prime) (ht : isTerm n) :
    n % 3 = 2 := by
  have hn2 : n ≠ 2 := by
    rintro rfl
    have hno : ¬ isTerm 2 := by
      unfold isTerm
      decide
    exact hno ht
  have hn3 : 3 ≤ n := by have hp2 := hn.two_le; omega
  let q := 2 * n - 1
  let p := q.minFac
  have hq : 1 < q := by dsimp [q]; omega
  have hp : p.Prime := Nat.minFac_prime (by omega : q ≠ 1)
  have hp2 := hp.two_le
  have hpD : p ∣ q := Nat.minFac_dvd q
  have hp_le : p ≤ q := Nat.le_of_dvd (by omega) hpD
  have hp_ne : p ≠ 2 := by
    intro h
    have hh : 2 ∣ q := h ▸ hpD
    have hm := Nat.mod_eq_zero_of_dvd hh
    dsimp [q] at hm
    omega
  have hn_odd : n % 2 = 1 := (hn.eq_two_or_odd).resolve_left hn2
  have hp_odd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp_ne
  have hnC : n.Coprime (p - 1) := hn.coprime_iff_not_dvd.mpr (by
    rintro ⟨k, hk⟩
    have hkpos : k ≠ 0 := by
      rintro rfl
      simp only [Nat.mul_zero] at hk
      omega
    have hklt : k < 2 := by
      by_contra hb
      have hh := Nat.mul_le_mul_left n (show 2 ≤ k by omega)
      dsimp [q] at hp_le
      omega
    have hk1 : k = 1 := by omega
    rw [hk1, Nat.mul_one] at hk
    omega)
  have hp3 : p = 3 := force_three_at_minFac hn.two_le ht hnC
  have hd : 3 ∣ q := hp3 ▸ hpD
  have hm := Nat.mod_eq_zero_of_dvd hd
  dsimp [q] at hm
  omega

private lemma one_power_at_n {n : ℕ} (ht : isTerm n) :
    (2 : ZMod n) ^ (n * (2 * n - 1) - 1) = 1 := by
  let B := n * (2 * n - 1)
  let x := (2 ^ (B - 1) - 1) % B
  obtain ⟨_, hx, _, _⟩ := ht
  change x % n = 0 at hx
  have hc : (x : ZMod n) = 0 :=
    (ZMod.natCast_eq_zero_iff x n).mpr (Nat.dvd_of_mod_eq_zero hx)
  change (((2 ^ (B - 1) - 1) % B : ℕ) : ZMod n) = 0 at hc
  rw [cast_mod_dvd (dvd_mul_right n (2 * n - 1)),
    Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hc
  exact sub_eq_zero.mp hc

/-- Squarefree candidates. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 12 = 1 → ¬ n.Prime → n.minFac < (2 * n - 1).minFac →
    (2 : ZMod n) ^ (n * (2 * n - 1) - 1) = 1 →
    (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 →
    Squarefree n → False

/-- Candidates with a repeated prime divisor. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 12 = 1 → ¬ n.Prime → n.minFac < (2 * n - 1).minFac →
    (2 : ZMod n) ^ (n * (2 * n - 1) - 1) = 1 →
    (2 : ZMod (2 * n - 1)) ^ (n * (2 * n - 1)) = -1 →
    ¬ Squarefree n → False

theorem main : H1 → H2 → OMA.R_oeis_a190638_R1.H2 := by
  intro h1 h2 n ht hn3
  have hn2 : 2 ≤ n := by
    have hn1 := ht.1
    by_contra hb
    have h : n = 1 := by omega
    subst n
    exact (by unfold isTerm; decide : ¬ isTerm 1) ht
  have hnot2 : n % 3 ≠ 2 := by omega
  have hmod4 := key n ht
  have hres : n % 12 = 1 := by omega
  have hnP : ¬ n.Prime := fun h => hnot2 (prime_member_mod_three h ht)
  have hsmall := smaller_factor hn2 ht hnot2
  have hOne := one_power_at_n ht
  have hMinus := minus_one_at_factor hn2 ht (p := 2 * n - 1) dvd_rfl
  by_cases hs : Squarefree n
  · exact h1 n hn2 hres hnP hsmall hOne hMinus hs
  · exact h2 n hn2 hres hnP hsmall hOne hMinus hs

end OMA.R_oeis_a190638_R1_H2_R1
