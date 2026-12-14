import MagicWord.Parsers
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime

namespace MagicWord.StageI

def bar : I →+* ZMod 487 := ZMod.castHom (by decide) _
def ω : I := g ^ 39447

theorem g_two : g * 2 = 1 := by decide
theorem omega_def : ω = g ^ 39447 := rfl

/- Certificates for the modular powers in Lemma 4.3, by repeated squaring. -/
private theorem evenStep {a b : I} {k n : ℕ} (h : g ^ k = a)
    (e : n = k * 2) (h' : a * a = b) : g ^ n = b := by rw [e, pow_mul, h, sq a, h']
private theorem oddStep {a b : I} {k n : ℕ} (h : g ^ k = a)
    (e : n = k * 2 + 1) (h' : a * a * g = b) : g ^ n = b := by rw [e, pow_succ, pow_mul, h, sq a, h']

private theorem pow1 : g ^ 1 = 118585 :=
  by decide
private theorem pow2 : g ^ 2 = 177877 :=
  evenStep pow1 (by decide) (by decide)
private theorem pow3 : g ^ 3 = 207523 :=
  oddStep pow1 (by decide) (by decide)
private theorem pow4 : g ^ 4 = 222346 :=
  evenStep pow2 (by decide) (by decide)
private theorem pow5 : g ^ 5 = 111173 :=
  oddStep pow2 (by decide) (by decide)
private theorem pow7 : g ^ 7 = 205670 :=
  oddStep pow3 (by decide) (by decide)
private theorem pow9 : g ^ 9 = 170002 :=
  oddStep pow4 (by decide) (by decide)
private theorem pow10 : g ^ 10 = 85001 :=
  evenStep pow5 (by decide) (by decide)
private theorem pow14 : g ^ 14 = 109074 :=
  evenStep pow7 (by decide) (by decide)
private theorem pow15 : g ^ 15 = 54537 :=
  oddStep pow7 (by decide) (by decide)
private theorem pow19 : g ^ 19 = 107170 :=
  oddStep pow9 (by decide) (by decide)
private theorem pow20 : g ^ 20 = 53585 :=
  evenStep pow10 (by decide) (by decide)
private theorem pow28 : g ^ 28 = 28929 :=
  evenStep pow14 (by decide) (by decide)
private theorem pow29 : g ^ 29 = 133049 :=
  oddStep pow14 (by decide) (by decide)
private theorem pow30 : g ^ 30 = 185109 :=
  evenStep pow15 (by decide) (by decide)
private theorem pow38 : g ^ 38 = 25737 :=
  evenStep pow19 (by decide) (by decide)
private theorem pow40 : g ^ 40 = 184311 :=
  evenStep pow20 (by decide) (by decide)
private theorem pow57 : g ^ 57 = 195989 :=
  oddStep pow28 (by decide) (by decide)
private theorem pow59 : g ^ 59 = 226874 :=
  oddStep pow29 (by decide) (by decide)
private theorem pow60 : g ^ 60 = 113437 :=
  evenStep pow30 (by decide) (by decide)
private theorem pow77 : g ^ 77 = 227245 :=
  oddStep pow38 (by decide) (by decide)
private theorem pow81 : g ^ 81 = 58672 :=
  oddStep pow40 (by decide) (by decide)
private theorem pow115 : g ^ 115 = 17025 :=
  oddStep pow57 (by decide) (by decide)
private theorem pow119 : g ^ 119 = 223410 :=
  oddStep pow59 (by decide) (by decide)
private theorem pow121 : g ^ 121 = 174437 :=
  oddStep pow60 (by decide) (by decide)
private theorem pow154 : g ^ 154 = 60641 :=
  evenStep pow77 (by decide) (by decide)
private theorem pow231 : g ^ 231 = 133638 :=
  oddStep pow115 (by decide) (by decide)
private theorem pow239 : g ^ 239 = 143194 :=
  oddStep pow119 (by decide) (by decide)
private theorem pow243 : g ^ 243 = 97888 :=
  oddStep pow121 (by decide) (by decide)
private theorem pow308 : g ^ 308 = 25536 :=
  evenStep pow154 (by decide) (by decide)
private theorem pow462 : g ^ 462 = 52175 :=
  evenStep pow231 (by decide) (by decide)
private theorem pow478 : g ^ 478 = 75741 :=
  evenStep pow239 (by decide) (by decide)
private theorem pow486 : g ^ 486 = 195775 :=
  evenStep pow243 (by decide) (by decide)
private theorem pow616 : g ^ 616 = 109715 :=
  evenStep pow308 (by decide) (by decide)
private theorem pow924 : g ^ 924 = 4843 :=
  evenStep pow462 (by decide) (by decide)
private theorem pow956 : g ^ 956 = 55309 :=
  evenStep pow478 (by decide) (by decide)
private theorem pow1232 : g ^ 1232 = 105799 :=
  evenStep pow616 (by decide) (by decide)
private theorem pow1849 : g ^ 1849 = 224628 :=
  oddStep pow924 (by decide) (by decide)
private theorem pow1913 : g ^ 1913 = 158444 :=
  oddStep pow956 (by decide) (by decide)
private theorem pow2465 : g ^ 2465 = 118723 :=
  oddStep pow1232 (by decide) (by decide)
private theorem pow3698 : g ^ 3698 = 33634 :=
  evenStep pow1849 (by decide) (by decide)
private theorem pow3827 : g ^ 3827 = 81243 :=
  oddStep pow1913 (by decide) (by decide)
private theorem pow4930 : g ^ 4930 = 197059 :=
  evenStep pow2465 (by decide) (by decide)
private theorem pow7396 : g ^ 7396 = 186995 :=
  evenStep pow3698 (by decide) (by decide)
private theorem pow7654 : g ^ 7654 = 11779 :=
  evenStep pow3827 (by decide) (by decide)
private theorem pow9861 : g ^ 9861 = 165971 :=
  oddStep pow4930 (by decide) (by decide)
private theorem pow14792 : g ^ 14792 = 118510 :=
  evenStep pow7396 (by decide) (by decide)
private theorem pow15309 : g ^ 15309 = 488 :=
  oddStep pow7654 (by decide) (by decide)
private theorem pow19723 : g ^ 19723 = 189668 :=
  oddStep pow9861 (by decide) (by decide)
private theorem pow29585 : g ^ 29585 = 210298 :=
  oddStep pow14792 (by decide) (by decide)
private theorem pow39447 : g ^ 39447 = 78152 :=
  oddStep pow19723 (by decide) (by decide)
private theorem pow59170 : g ^ 59170 = 108205 :=
  evenStep pow29585 (by decide) (by decide)
private theorem pow78894 : g ^ 78894 = 159016 :=
  evenStep pow39447 (by decide) (by decide)
private theorem pow118341 : g ^ 118341 = 1 :=
  oddStep pow59170 (by decide) (by decide)

theorem omega_val : ω = 78152 := pow39447
theorem g_period : g ^ 118341 = 1 := pow118341
theorem omega_cube : ω ^ 3 = 1 := by rw [omega_def, ← pow_mul]; exact g_period
theorem step_pow : ∃ n : ℕ, (488 : I) = g ^ n := ⟨15309, pow15309.symm⟩
theorem omega_bar : bar ω ≠ 1 := by rw [omega_def, pow39447]; decide

theorem g_order : orderOf (bar g) = 243 := by
  apply orderOf_eq_prime_pow (p := 3) (n := 4)
  · rw [← map_pow, show 3 ^ 4 = 81 by rfl, pow81]; decide
  · rw [← map_pow, show 3 ^ (4 + 1) = 243 by rfl, pow243]; decide

private theorem prime487 : Nat.Prime 487 := by norm_num

private theorem neg_order : orderOf (-g) = 236682 := by
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
  · rw [Even.neg_pow (by exact ⟨118341, rfl⟩), show 236682 = 118341 * 2 by rfl,
      pow_mul, g_period, one_pow]
  intro q hq h
  change q ∣ 2 * 3 ^ 5 * 487 at h
  rcases hq.dvd_mul.mp h with h | h
  · rcases hq.dvd_mul.mp h with h | h
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h
      change (-g) ^ 118341 ≠ 1
      rw [Odd.neg_pow (by exact ⟨59170, rfl⟩), g_period]; decide
    · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h)
      change (-g) ^ 78894 ≠ 1
      rw [Even.neg_pow (by exact ⟨39447, rfl⟩), pow78894]; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hq prime487).mp h
    change (-g) ^ 486 ≠ 1
    rw [Even.neg_pow (by exact ⟨243, rfl⟩), pow486]; decide

theorem unit_of_bar (u : I) (h : bar u ≠ 0) : IsUnit u := by
  rw [← ZMod.natCast_zmod_val u, ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by decide),
    Nat.coprime_comm, prime487.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff]
  rwa [← map_natCast bar, ZMod.natCast_zmod_val]

theorem unit_pow (u : I) (h : bar u ≠ 0) :
    (∃ n : ℕ, u = g ^ n) ∨ (∃ n : ℕ, -u = g ^ n) := by
  let a : Iˣ := ⟨-g, -2, by rw [neg_mul_neg, g_two], by rw [neg_mul_neg, mul_comm, g_two]⟩
  have ht : Subgroup.zpowers a = ⊤ := by
    rw [← Subgroup.card_eq_iff_eq_top, Nat.card_zpowers, ← orderOf_units,
      Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime_pow prime487 (by decide)]
    exact neg_order
  have hu := unit_of_bar u h
  have hm : hu.unit ∈ Subgroup.zpowers a := by rw [ht]; trivial
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp
    ((isOfFinOrder_of_finite a).mem_powers_iff_mem_zpowers.mpr hm)
  have hh : (-g) ^ n = u := by
    change (a.val) ^ n = u
    rw [← Units.val_pow_eq_pow_val, hn, hu.unit_spec]
  rcases Nat.even_or_odd n with he | ho
  · exact .inl ⟨n, by rw [← hh, he.neg_pow]⟩
  · exact .inr ⟨n, by rw [← hh, ho.neg_pow, neg_neg]⟩

end MagicWord.StageI
