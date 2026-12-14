import MagicWord.StageI.Affine

/-!
# The character in §4.4

We use the graph of the character. A word has a value when both families
of translates evaluate to powers of the central element and the weighted
sum of the corresponding exponents is that value. Thus the domain may be
larger than the subgroup N of the paper. Only the zero fibre needs to be
constructed as a subgroup of the free group.
-/

namespace MagicWord.StageI
namespace Character

private abbrev FieldP := ZMod 487

variable {G : Type} [Group G] {z : G}

private theorem add_exponents (ho : orderOf z = p) (a b : FieldP) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact (ho ▸ pow_mod_orderOf z (a.val + b.val) :
    z ^ ((a.val + b.val) % p) = z ^ (a.val + b.val))

private theorem neg_exponent (ho : orderOf z = p) (a : FieldP) :
    z ^ (-a).val = (z ^ a.val)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← add_exponents ho, neg_add_cancel, ZMod.val_zero, pow_zero]

private theorem unique_exponent (ho : orderOf z = p) {a b : FieldP}
    (h : z ^ a.val = z ^ b.val) : a = b := by
  apply ZMod.val_injective
  have e := RightCancelMonoid.pow_inj_mod.mp h
  rw [ho, Nat.mod_eq_of_lt a.val_lt, Nat.mod_eq_of_lt b.val_lt] at e
  exact e

section Character

variable {D : Type} [Fintype D] {f f₀ : D → F I →* G} {weight : D → FieldP}
  {x y : FieldP} {u v : F I}

private def Value (z : G) (f f₀ : D → F I →* G) (weight : D → FieldP)
    (u : F I) (x : FieldP) : Prop :=
  ∃ l r : D → FieldP, (∀ i, f i u = z ^ (l i).val ∧ f₀ i u = z ^ (r i).val) ∧
    ∑ i, weight i * (l i + r i) = x

private theorem Value.unique (ho : orderOf z = p)
    (hu : Value z f f₀ weight u x) (hv : Value z f f₀ weight u y) : x = y := by
  obtain ⟨l, r, h, rfl⟩ := hu
  obtain ⟨l', r', h', rfl⟩ := hv
  have hl : l = l' := funext fun i => unique_exponent ho ((h i).1.symm.trans (h' i).1)
  have hr : r = r' := funext fun i => unique_exponent ho ((h i).2.symm.trans (h' i).2)
  rw [hl, hr]

private theorem Value.one : Value z f f₀ weight 1 0 :=
  ⟨0, 0, by simp, by simp⟩

private theorem Value.mul (ho : orderOf z = p)
    (hu : Value z f f₀ weight u x) (hv : Value z f f₀ weight v y) :
    Value z f f₀ weight (u * v) (x + y) := by
  obtain ⟨l, r, h, rfl⟩ := hu
  obtain ⟨l', r', h', rfl⟩ := hv
  refine ⟨l + l', r + r', ?_, ?_⟩
  · intro i
    simp only [map_mul, (h i).1, (h i).2, (h' i).1, (h' i).2, Pi.add_apply, add_exponents ho,
      and_self]
  · simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun _ _ => congrArg (_ * ·) (add_add_add_comm ..)

private theorem Value.inv (ho : orderOf z = p) (hu : Value z f f₀ weight u x) :
    Value z f f₀ weight u⁻¹ (-x) := by
  obtain ⟨l, r, h, rfl⟩ := hu
  refine ⟨-l, -r, ?_, ?_⟩
  · intro i
    simp only [map_inv, (h i).1, (h i).2, Pi.neg_apply, neg_exponent ho, and_self]
  · simp only [Pi.neg_apply, ← neg_add, mul_neg, Finset.sum_neg_distrib]

private theorem Value.pow (ho : orderOf z = p) (hu : Value z f f₀ weight u x) (n : ℕ) :
    Value z f f₀ weight (u ^ n) (n * x) := by
  induction n with
  | zero => simpa using (Value.one (z := z) (f := f) (f₀ := f₀) (weight := weight))
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul ho hu

private theorem Value.conj (hz : z ∈ Subgroup.center G)
    (hu : Value z f f₀ weight u x) (v : F I) :
    Value z f f₀ weight (v * u * v⁻¹) x := by
  obtain ⟨l, r, h, hsum⟩ := hu
  refine ⟨l, r, ?_, hsum⟩
  intro i
  have c (a : G) (n : ℕ) : a * z ^ n * a⁻¹ = z ^ n := by
    rw [Subgroup.mem_center_iff.mp ((Subgroup.center G).pow_mem hz n) a,
      mul_inv_cancel_right]
  simp only [map_mul, map_inv, (h i).1, (h i).2, c, and_self]

/-- Lemma 4.9 for characters obtained by central evaluations. -/
private theorem order_of_value (W : F I) (hz : z ∈ Subgroup.center G) (ho : orderOf z = p)
    (h : ∀ φ, Gamma φ → Value z f f₀ weight (φ W) 1) :
    orderOf (q1 W W) = p := by
  let L : Subgroup (F I) :=
    { carrier := {w | Value z f f₀ weight w 0}
      one_mem' := Value.one
      mul_mem' := fun ha hb => by simpa using Value.mul ho ha hb
      inv_mem' := fun ha => by simpa using Value.inv ho ha }
  haveI : L.Normal := ⟨fun _ hu v => Value.conj hz hu v⟩
  have hw : Value z f f₀ weight W 1 := h _ .id
  have hL : Subgroup.normalClosure (rels1 W) ≤ L := by
    apply Subgroup.normalClosure_le_normal
    intro r hr
    change Value z f f₀ weight r 0
    rcases hr with hr | ⟨i, hr⟩ | ⟨φ, hφ, hr⟩
    · rw [hr]
      simpa [p] using hw.pow ho p
    · rw [hr, br, mul_assoc, mul_assoc]
      have hc := hw.conj hz (FreeGroup.of i)⁻¹
      rw [inv_inv, mul_assoc] at hc
      simpa using Value.mul ho (hw.inv ho) hc
    · rw [hr]
      simpa using Value.mul ho (h φ hφ) (hw.inv ho)
  haveI : Fact p.Prime := ⟨by norm_num [p]⟩
  apply orderOf_eq_prime
  · rw [← map_pow]
    exact PresentedGroup.one_of_mem (.inl rfl)
  · intro e
    have hx : W ∈ L := hL (PresentedGroup.mk_eq_one_iff.mp e)
    exact one_ne_zero (hw.unique ho hx)

end Character

private def delta (P : Prop) [Decidable P] : FieldP := if P then 1 else 0

private theorem delta_difference (ho : orderOf z = p) (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then z else 1) * (if Q then z else 1)⁻¹ = z ^ (delta P - delta Q).val := by
  rw [sub_eq_add_neg, add_exponents ho, neg_exponent ho]
  by_cases hp : P <;> by_cases hq : Q <;> simp [delta, hp, hq, show (1 : FieldP).val = 1 by decide]

/-- The coefficients from Lemma 4.10 and Lemma 4.11 respectively. -/
private def left (a h : I) : FieldP :=
  delta (bar a = 1 ∧ h = -a) - delta (bar a = -1 ∧ h = a)

private def right (a h : I) : FieldP :=
  delta (bar a = -1 ∧ h = 0) - delta (bar a = 1 ∧ h = -a)

private theorem cancellation (a h : I) :
    left a h + right a h = delta (bar a = -1 ∧ h = 0) - delta (bar a = -1 ∧ h = a) := by
  unfold left right
  rw [add_comm, sub_add_sub_cancel]

private theorem translate (b t : I) :
    ∑ k : I, bar k * delta (t + k = b) = bar (b - t) := by
  simp only [delta, show ∀ k : I, t + k = b ↔ k = b - t from
    fun k => by rw [add_comm, eq_sub_iff_add_eq], mul_ite, mul_one, mul_zero]
  simp

/-- At the two contributing positions, subtracting the weights gives 1. -/
private theorem inner_sum (a t : I) :
    ∑ k : I, bar k * (left a (t + k) + right a (t + k)) =
      if bar a = -1 then 1 else 0 := by
  simp only [cancellation]
  by_cases ha : bar a = -1
  · simp only [ha, true_and, if_true, mul_sub, Finset.sum_sub_distrib, translate]
    rw [map_sub, map_sub, map_zero, ha]
    ring
  · simp [delta, ha]

private def rep (d : FieldPˣ) : I := ((d : FieldP).val : I)

private theorem bar_rep (d : FieldPˣ) : bar (rep d) = (d : FieldP) := by
  rw [rep, map_natCast, ZMod.natCast_zmod_val]

private instance : Fact (Nat.Prime 487) := ⟨by norm_num⟩

/-- Exactly one multiplier brings the signed slope to -1. -/
private theorem full_sum (a h : I) (ha : bar a ≠ 0) :
    ∑ i : FieldPˣ × I, bar i.2 * (left (a * rep i.1) (h * rep i.1 + i.2) +
      right (a * rep i.1) (h * rep i.1 + i.2)) = 1 := by
  let d₀ := (Units.mk0 (bar a) ha)⁻¹ * (-1)
  have hs (d : FieldPˣ) : bar (a * rep d) = -1 ↔ d = d₀ := by
    rw [map_mul, bar_rep, show d₀ = (Units.mk0 (bar a) ha)⁻¹ * (-1) by rfl,
      eq_inv_mul_iff_mul_eq, ← Units.val_inj]
    rfl
  simp only [Fintype.sum_prod_type, inner_sum, hs]
  simp

end Character

open Character in
/-- The order assertion of Theorem 4.2, from the two evaluation formulae of
Lemmas 4.10 and 4.11. -/
theorem character {G : Type} [Group G] (W : F I) (z : G)
    (hz : z ∈ Subgroup.center G) (ho : orderOf z = p) (ρ ρ₀ : F I →* G)
    (heval : ∀ a h b, Good a b →
      ρ (aff a h b W) = (if bar a = 1 ∧ h = -a then z else 1) *
        (if bar a = -1 ∧ h = a then z else 1)⁻¹ ∧
      ρ₀ (aff a h b W) = (if bar a = -1 ∧ h = 0 then z else 1) *
        (if bar a = 1 ∧ h = -a then z else 1)⁻¹) :
    orderOf (q1 W W) = p := by
  have hrep (d : FieldPˣ) : ∃ e, Good (rep d) e :=
    good_exists _ (by rw [bar_rep]; exact d.ne_zero)
  choose e he using hrep
  let τ (i : FieldPˣ × I) := aff (rep i.1) i.2 (e i.1)
  refine order_of_value (f := fun i => ρ.comp (τ i)) (f₀ := fun i => ρ₀.comp (τ i))
    (weight := fun i => bar i.2) W hz ho ?_
  intro φ hφ
  obtain ⟨a, h, b, ha, rfl⟩ := affine hφ
  refine ⟨fun i => left (a * rep i.1) (h * rep i.1 + i.2),
    fun i => right (a * rep i.1) (h * rep i.1 + i.2), ?_, full_sum a h ha.nz⟩
  rintro ⟨d, k⟩
  have hc : τ (d, k) (aff a h b W) = aff (a * rep d) (h * rep d + k) (b ^^ e d) W :=
    DFunLike.congr_fun (aff_comp a h (rep d) k b (e d)) W
  obtain ⟨h₁, h₂⟩ := heval _ (h * rep d + k) _ (ha.mul (he d))
  simp only [MonoidHom.comp_apply, hc, h₁, h₂, left, right, delta_difference ho, and_self]

end MagicWord.StageI
