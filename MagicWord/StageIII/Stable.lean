import MagicWord.StageIII.Model
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Adjoining the stable letter in Proposition 6.4(2)

Instead of picking a separate abstract cyclic group of order `p`, take a
second copy of the model and use `δ` in that factor as `ζ`. Only its cyclic
subgroup is used.  The two triples generate isomorphic subgroups because
their maps from the free abelian group of rank three have identical kernels.
-/

namespace MagicWord.StageIII
variable {G H : Type} [Group G] [Group H]

/-- A form of Mathlib's HNN theorem suitable for a pair of tuples. -/
theorem align (f g : H →* G) (he : f.ker = g.ker) :
    ∃ (T : Type) (_ : Group T) (j : G →* T) (b : T),
      Function.Injective j ∧ ∀ h, rot b (j (f h)) = j (g h) := by
  let e₁ := QuotientGroup.quotientKerEquivRange f
  let e₂ := QuotientGroup.quotientKerEquivRange g
  let ψ := (e₁.symm.trans (QuotientGroup.quotientMulEquivOfEq he)).trans e₂
  have hp (h : H) : ψ (f.rangeRestrict h) = g.rangeRestrict h := by
    change e₂ (QuotientGroup.quotientMulEquivOfEq he
      (e₁.symm (e₁ (QuotientGroup.mk h)))) = _
    rw [MulEquiv.symm_apply_apply, QuotientGroup.quotientMulEquivOfEq_mk]
    rfl
  refine ⟨HNNExtension G f.range g.range ψ, _, HNNExtension.of, HNNExtension.t⁻¹,
    HNNExtension.of_injective ψ, fun h => ?_⟩
  rw [rot_apply, inv_inv]
  have hh := HNNExtension.equiv_eq_conj (φ := ψ) (f.rangeRestrict h)
  rw [hp] at hh
  exact hh.symm

abbrev Z := Multiplicative ℤ

/-- A commuting pair, with the first coordinate infinite cyclic. -/
def triple (a d : G) (h : Commute a d) (z e : H) (hz : Commute z e) :
    Z × Z × Z →* G × H where
  toFun m := (a ^ m.1.toAdd * d ^ m.2.1.toAdd, z ^ m.2.1.toAdd * e ^ m.2.2.toAdd)
  map_one' := by simp
  map_mul' := by
    rintro ⟨i,j,k⟩ ⟨l,m,n⟩
    simp only [Prod.mk_mul_mk, toAdd_mul, zpow_add]
    rw [(h.zpow_zpow _ _).mul_mul_mul_comm, (hz.zpow_zpow _ _).mul_mul_mul_comm]

theorem first_zero {a d : G × Z} (ha : a.2.toAdd ≠ 0) (hd : d.2 = 1)
    {i j : ℤ} (h : a ^ i * d ^ j = 1) : i = 0 := by
  have he := congrArg (fun x : G × Z => x.2.toAdd) h
  change ((a.2 ^ i) * (d.2 ^ j)).toAdd = 0 at he
  rw [hd, one_zpow, mul_one, toAdd_zpow, zsmul_eq_mul, mul_eq_zero] at he
  exact he.resolve_right ha

theorem align_triples (a d s e : G × Z) (had : Commute a d) (hse : Commute s e)
    (ha : a.2.toAdd ≠ 0) (hs : s.2.toAdd ≠ 0) (hd : d.2 = 1) (he : e.2 = 1)
    (ho : orderOf d = orderOf e) :
    ∃ (T : Type) (_ : Group T) (j : (G × Z) →* T) (b ζ : T), Function.Injective j ∧
      rot b (j a) = j s ∧ rot b (j d) = j e * ζ ∧ rot b ζ = ζ ∧
      Commute ζ (j e) ∧ ∀ n : ℕ, ζ ^ n = 1 → orderOf d ∣ n := by
  let f := triple a d had 1 d (Commute.one_left _)
  let g := triple s e hse d d (Commute.refl _)
  have hh (n : ℤ) : d ^ n = 1 ↔ e ^ n = 1 := by
    rw [← orderOf_dvd_iff_zpow_eq_one, ← orderOf_dvd_iff_zpow_eq_one, ho]
  have hk : f.ker = g.ker := by
    ext ⟨i,j,k⟩
    change (a ^ i.toAdd * d ^ j.toAdd, (1 : G × Z) ^ j.toAdd * d ^ k.toAdd) = (1,1) ↔
      (s ^ i.toAdd * e ^ j.toAdd, d ^ j.toAdd * d ^ k.toAdd) = (1,1)
    rw [Prod.mk.injEq (_ * _) _ _ _, Prod.mk.injEq (s ^ _ * _) _ _ _, one_zpow, one_mul]
    constructor
    · rintro ⟨hi,hk⟩
      have hz := first_zero ha hd hi
      rw [hz, zpow_zero, one_mul] at hi
      rw [hz, zpow_zero, one_mul, (hh _).mp hi, hi, one_mul, hk]
      exact ⟨rfl,rfl⟩
    · rintro ⟨hi,hk⟩
      have hz := first_zero hs he hi
      rw [hz, zpow_zero, one_mul] at hi
      rw [(hh _).mpr hi, one_mul] at hk
      rw [hz, zpow_zero, one_mul, (hh _).mpr hi, hk]
      exact ⟨rfl,rfl⟩
  obtain ⟨T,gt,j,b,hj,hb⟩ := align f g hk
  let l := MonoidHom.inl (G × Z) (G × Z)
  let r := MonoidHom.inr (G × Z) (G × Z)
  refine ⟨T,gt,j.comp l,b,j (r d),hj.comp (fun i k hh => congrArg Prod.fst hh),
    ?_,?_,?_,?_,?_⟩
  · simpa [f,g,triple,l] using hb (Multiplicative.ofAdd 1,1,1)
  · have ht := hb (1,Multiplicative.ofAdd 1,1)
    simp [f,g,triple] at ht
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul]
    simpa [l,r] using ht
  · simpa [f,g,triple,r] using hb (1,1,Multiplicative.ofAdd 1)
  · have hc : Commute (r d) (l e) := by
      change (1,d) * (e,1) = (e,1) * (1,d)
      simp only [Prod.mk_mul_mk, mul_one, one_mul]
    exact hc.map j
  · intro n hn
    rw [← map_pow, ← map_pow, ← map_one j] at hn
    exact orderOf_dvd_iff_pow_eq_one.mpr (congrArg Prod.snd (hj hn))

end MagicWord.StageIII
