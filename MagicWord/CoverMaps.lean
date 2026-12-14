import MagicWord.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Central extensions from two evaluations (§4.4 and Proposition 6.4)

The two evaluations on a common free group compare the kernels
in opposite directions. The first comparison gives an epimorphism from the
image of f. The second gives centrality of its kernel.
-/
namespace MagicWord

theorem cover_of_maps {S K G : Type} [Group K] [Group G]
    (f : F S →* G) (g : F S →* K) (hg : Function.Surjective g)
    (hk : ∀ r, f r = 1 → g r = 1)
    (hc : ∀ r, g r = 1 → ∀ s, Commute (f r) (f s)) : CentralCover K G := by
  have le : f.rangeRestrict.ker ≤ g.ker := fun r hr =>
    hk r (congrArg Subtype.val (MonoidHom.mem_ker.mp hr))
  let π := f.rangeRestrict.liftOfSurjective f.rangeRestrict_surjective ⟨g, le⟩
  have he (r : F S) : π (f.rangeRestrict r) = g r :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  refine ⟨f.range, π, ?_, ?_⟩
  · intro y
    obtain ⟨r, rfl⟩ := hg y
    exact ⟨_, he r⟩
  · intro u hu
    obtain ⟨r, rfl⟩ := f.rangeRestrict_surjective u
    rw [MonoidHom.mem_ker, he] at hu
    refine Subgroup.mem_center_iff.mpr fun v => ?_
    obtain ⟨s, rfl⟩ := f.rangeRestrict_surjective v
    exact Subtype.ext (hc r hu s).symm.eq

end MagicWord
