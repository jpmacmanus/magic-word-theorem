import MagicWord.StageI.Arithmetic

/-!
# Checking the generators in Definition 4.1

The parser uses positive compositions of the three substitutions chosen
in §4.2. We compare this predicate to membership in the subgroup generated
by the three automorphisms in Definition 4.1, including doubling.
-/

namespace MagicWord.StageI

private def auto (f g : F I →* F I) (l : g.comp f = MonoidHom.id _)
    (r : f.comp g = MonoidHom.id _) : MulAut (F I) where
  toFun := f
  invFun := g
  left_inv x := DFunLike.congr_fun l x
  right_inv x := DFunLike.congr_fun r x
  map_mul' := f.map_mul

def translation : MulAut (F I) :=
  auto shift (FreeGroup.lift fun i => FreeGroup.of (i - 1))
    (by ext i; simp [shift]) (by ext i; simp [shift])

def doubling : MulAut (F I) :=
  auto (FreeGroup.lift fun i => FreeGroup.of (2 * i)) scale
    (by ext i; simp [scale, ← mul_assoc, g_two])
    (by ext i; simp [scale, ← mul_assoc, show 2 * g = 1 by rw [mul_comm, g_two]])

def signedReflection : MulAut (F I) :=
  auto MagicWord.flip MagicWord.flip (by ext i; simp [MagicWord.flip])
    (by ext i; simp [MagicWord.flip])

/-- The subgroup $Γ$ as given in Definition 4.1. -/
def gammaGroup : Subgroup (MulAut (F I)) :=
  Subgroup.closure {translation, doubling, signedReflection}

private theorem gamma_translate (n : ℕ) :
    Gamma (FreeGroup.lift fun i => FreeGroup.of (i + (n : I))) := by
  induction n with
  | zero =>
    convert Gamma.id using 1
    ext i; simp
  | succ n ih =>
    convert Gamma.shift ih using 1
    ext i; simp [shift, add_assoc]

private theorem gamma_dilate (n : ℕ) :
    Gamma (FreeGroup.lift fun i => FreeGroup.of (g ^ n * i)) := by
  induction n with
  | zero =>
    convert Gamma.id using 1
    ext i; simp
  | succ n ih =>
    convert Gamma.scale ih using 1
    ext i; simp [scale, pow_succ', mul_assoc]

private theorem gamma_of_mem {e : MulAut (F I)} (h : e ∈ gammaGroup) :
    Gamma e.toMonoidHom ∧ Gamma (e⁻¹).toMonoidHom := by
  unfold gammaGroup at h
  induction h using Subgroup.closure_induction with
  | mem e he =>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · refine ⟨Gamma.shift .id, ?_⟩
      change Gamma (FreeGroup.lift fun i => FreeGroup.of (i - 1))
      simpa only [ZMod.natCast_zmod_val, sub_eq_add_neg] using gamma_translate (-1 : I).val
    · refine ⟨?_, Gamma.scale .id⟩
      have htwo : g ^ 118340 = 2 := by
        rw [← mul_one (g ^ 118340), ← g_two, ← mul_assoc, ← pow_succ, g_period, one_mul]
      change Gamma (FreeGroup.lift fun i => FreeGroup.of (2 * i))
      simpa only [htwo] using gamma_dilate 118340
    · exact ⟨Gamma.flip .id, Gamma.flip .id⟩
  | one => exact ⟨Gamma.id, Gamma.id⟩
  | mul e f _ _ he hf =>
    rw [mul_inv_rev]
    exact ⟨Gamma.comp he.1 hf.1, Gamma.comp hf.2 he.2⟩
  | inv e _ he => rw [inv_inv]; exact he.symm

theorem gamma_iff (f : F I →* F I) :
    Gamma f ↔ ∃ e ∈ gammaGroup, e.toMonoidHom = f := by
  constructor
  · intro h
    induction h with
    | id => exact ⟨1, gammaGroup.one_mem, rfl⟩
    | shift _ ih =>
      obtain ⟨e, he, rfl⟩ := ih
      exact ⟨translation * e, gammaGroup.mul_mem (Subgroup.subset_closure (by simp)) he, rfl⟩
    | scale _ ih =>
      obtain ⟨e, he, rfl⟩ := ih
      exact ⟨doubling⁻¹ * e, gammaGroup.mul_mem
        (gammaGroup.inv_mem (Subgroup.subset_closure (by simp))) he, rfl⟩
    | flip _ ih =>
      obtain ⟨e, he, rfl⟩ := ih
      exact ⟨signedReflection * e, gammaGroup.mul_mem (Subgroup.subset_closure (by simp)) he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact (gamma_of_mem he).1

end MagicWord.StageI
