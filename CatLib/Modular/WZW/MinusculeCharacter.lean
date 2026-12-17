/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:54:53 +08:00
-/
module

public import CatLib.Modular.WZW.Minuscule
public import CatLib.Modular.WZW.WeightCharacter
import CatLib.Modular.WZW.Gaussian
import CatLib.LieTheory.RootSystem.InversionLength

/-! # Weyl characters and pivotal dimensions of minuscule WZW modules

Multiply the orbit sum by the Weyl denominator and regroup by orbit
points. Every non-dominant point has a coordinate `-1`, so after
shifting by ρ it lies on a simple wall. Only the highest weight survives.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open LieTheory.Affine CategoryTheory QuantumGroup.Lusztig
open scoped Classical
set_option backward.isDefEq.respectTransparency false

namespace DynkinType
variable (t : DynkinType)

/-- The formal alternant vanishes on a reflecting hyperplane. -/
theorem translatedSum_wall (y : t.levelForm.lattice) (i : (t.realisation ℝ).idx)
    (hi : (t.rootPairing ℝ).root' i y = 0) : t.translatedSum 0 y = 0 := by
  let P := t.rootPairing ℝ
  let s : t.WeylGroup := ⟨P.coreflection i, Subgroup.subset_closure (Set.mem_range_self i)⟩
  have hs : s.val y = y.val := by
    change P.coreflection i y = _
    rw [P.coreflection_apply, hi, zero_smul, sub_zero]
  let f := fun w : t.WeylGroup => Finsupp.single
    (0 + (⟨w.val y,t.levelForm.stable w y⟩ : t.levelForm.lattice)) (sign P w)
  have skew (w : t.WeylGroup) : f (w*s) = -f w := by
    have e : (⟨(w*s).val y,t.levelForm.stable (w*s) y⟩ : t.levelForm.lattice) =
        ⟨w.val y,t.levelForm.stable w y⟩ := Subtype.ext (congrArg w.val hs)
    unfold f
    rw [e, map_mul, show sign P s = -1 from sign_reflection P i, mul_neg_one,
      Finsupp.single_neg]
  have e : -(∑ w, f w) = ∑ w, f w := by
    rw [← Finset.sum_neg_distrib]
    simp_rw [← skew]
    exact Equiv.sum_comp (Equiv.mulRight s) f
  ext x
  have h : -(∑ w, f w) x = (∑ w, f w) x := DFunLike.congr_fun e x
  change (∑ w, f w) x = 0
  linear_combination (-1/2 : ℂ) * h

private theorem dominant (x : t.levelForm.lattice) (h : ∀ i, 0 ≤ t.dynkinCoordinates x i) :
    ∀ i ∈ (t.base ℝ).flip.support, 0 ≤ (t.rootPairing ℝ).flip.coroot' i x := by
  intro j hj
  obtain ⟨i,e⟩ := (t.simpleIndex ℝ).surjective ⟨j,hj⟩
  change 0 ≤ (t.rootPairing ℝ).root' j x
  rw [← show (t.simpleIndex ℝ i).val = j from congrArg Subtype.val e]
  have hi : 0 ≤ (t.dynkinCoordinates x i : ℝ) := by exact_mod_cast h i
  rw [t.dynkinCoordinates_apply, t.levelForm.symmetric.eq, t.levelForm_simple] at hi
  exact nonneg_of_mul_nonneg_right hi
    (by exact_mod_cast (t.corootScale_pos i : 0 < t.lacing / t.d i))

/-- The closed dominant chamber meets each unshifted weight orbit at most once. -/
theorem dominant_unique (x y : t.levelForm.lattice) (w : t.WeylGroup) (hw : w.val x = y.val)
    (hx : ∀ i, 0 ≤ t.dynkinCoordinates x i) (hy : ∀ i, 0 ≤ t.dynkinCoordinates y i) :
    y = x := by
  let P := t.rootPairing ℝ
  let := Fintype.ofFinite (t.realisation ℝ).idx
  have h : w.val ∈ ((RootPairing.Equiv.weightHom P.flip).domRestrict P.flip.weylGroup).range :=
    P.flip.range_weylGroup_weightHom.symm ▸ w.property
  obtain ⟨u,hu⟩ := h
  have e : u • x.val = y.val := (congrArg (fun g : (Fin t.rank → ℝ) ≃ₗ[ℝ] _ => g x) hu).trans hw
  apply Subtype.ext
  rw [← e]
  exact LieTheory.WeylWord.dominant_unique (t.base ℝ).flip (t.dominant _ hx) u
    (by rw [e]; exact t.dominant _ hy)

end DynkinType

namespace Weight
variable {t : DynkinType} {k : ℕ} (a : Weight t k)

/-- The finite Weyl group permutes the unshifted weights. -/
def orbitPerm (w : t.WeylGroup) : Equiv.Perm a.Orbit :=
  let f := fun x : a.Orbit => (⟨⟨w.val x.val,t.levelForm.stable w x.val⟩,by
    obtain ⟨v,hv⟩ := x.property
    exact ⟨w*v,Subtype.ext (congrArg (fun z : t.levelForm.lattice => w.val z) hv)⟩⟩ : a.Orbit)
  Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun _ _ h =>
    Subtype.ext (Subtype.ext (w.val.injective
      (congrArg (fun x : a.Orbit => x.val.val) h))))

theorem orbit_translatedSum (y : t.levelForm.lattice) :
    ∑ x : a.Orbit, t.translatedSum x.val y =
      ∑ x : a.Orbit, t.translatedSum 0 (x.val + y) := by
  unfold DynkinType.translatedSum
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := a.Orbit))]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Equiv.sum_comp (a.orbitPerm w)]
  apply Finset.sum_congr rfl
  intro x _
  rw [zero_add]
  congr 1
  apply Subtype.ext
  exact (map_add w.val x.val.val y.val).symm

variable (ha : a.IsMinuscule)

include ha in
theorem shifted_orbit_wall (x : a.Orbit) (hx : x ≠ a.orbitTop) :
    t.translatedSum 0 (x.val + t.weylVector) = 0 := by
  have neg : ∃ i, t.dynkinCoordinates x.val i = -1 := by
    by_contra! h
    obtain ⟨w,hw⟩ := x.property
    apply hx
    apply Subtype.ext
    refine t.dominant_unique a.vector x.val w (congrArg Subtype.val hw) ?_ ?_
    · intro i
      simp [vector]
    · intro i
      have := a.orbit_bound ha x i
      specialize h i
      omega
  obtain ⟨i,hi⟩ := neg
  apply t.translatedSum_wall _ (t.simpleIndex ℝ i)
  apply (mul_eq_zero.mp (show (↑(t.lacing / t.d i) : ℝ) *
      (t.rootPairing ℝ).root' (t.simpleIndex ℝ i)
        (x.val + t.weylVector : t.levelForm.lattice) = 0 from ?_)).resolve_left
    (by exact_mod_cast (t.corootScale_pos i).ne')
  rw [← t.levelForm_simple, t.levelForm.symmetric.eq, Submodule.coe_add,
    LinearMap.map_add₂, ← t.dynkinCoordinates_apply, t.weylVector_pairing, hi]
  norm_num

/-- The formal Weyl character identity, with the denominator cleared. -/
theorem minuscule_hasWeylCharacter :
    t.HasWeylCharacter k (I := a.Orbit) (a.minusculeModule ha).p a := by
  change (∑ i : a.Orbit, t.translatedSum (t.dynkinCoordinates.symm (t.dynkinCoordinates i.val))
    (vacuum t k).shifted) = t.translatedSum 0 a.shifted
  simp only [Equiv.symm_apply_apply, shifted_vacuum]
  rw [a.orbit_translatedSum, Finset.sum_eq_single_of_mem a.orbitTop (Finset.mem_univ _)
    (fun x _ hx => a.shifted_orbit_wall ha x hx), shifted_eq]
  rfl

/-- The actual pivot trace equals the positive WZW sine product. -/
theorem minuscule_pivotalDim :
    ((t.pivotal k).dim (a.minusculeRep ha)).asHom.hom.hom (1 : ℂ) = (a.qdim : ℂ) :=
  t.pivotalDim_eq_qdim k (I := a.Orbit) (a.minusculeModule ha).p a (a.minuscule_hasWeylCharacter ha)

theorem minuscule_pivotalDim_ne_zero :
    ((t.pivotal k).dim (a.minusculeRep ha)).asHom.hom.hom (1 : ℂ) ≠ 0 := by
  rw [minuscule_pivotalDim]
  exact Complex.ofReal_ne_zero.mpr a.qdim_pos.ne'

/-- Distinct minuscule labels give disjoint sets of integral weights. -/
theorem minuscule_hom_eq_zero {b : Weight t k} (hb : b.IsMinuscule) (h : a ≠ b)
    (f : a.minusculeModule ha ⟶ b.minusculeModule hb) : f = 0 := by
  have top : f.val.hom.hom (a.minusculeVector ha) = 0 := by
    apply (b.minusculeModule hb).p.basis.ext_elem
    intro j
    rw [map_zero, Finsupp.zero_apply]
    by_contra hne
    let x : b.Orbit := j
    have he : t.dynkinCoordinates x.val = t.dynkinCoordinates a.vector :=
      WeightModule.preserves f a.orbitTop j hne
    obtain ⟨w,hw⟩ := x.property
    have hy := hw.trans (t.dynkinCoordinates.injective he)
    have e : a.vector = b.vector := t.dominant_unique b.vector a.vector w
      (congrArg Subtype.val hy) (by simp [vector]) (by simp [vector])
    apply h
    apply Subtype.ext
    funext i
    have hi := congrArg (fun z => t.dynkinCoordinates z i) e
    simpa [vector] using hi
  apply WeightModule.hom_ext
  apply FiniteModuleRep.hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  obtain ⟨r,hr⟩ := a.minusculeVector_cyclic ha v
  change f.val.hom.hom v = 0
  rw [← hr]
  exact (f.val.comm r _).trans (by rw [top, map_zero])

/-- The minuscule simples are pairwise nonisomorphic. -/
theorem minuscule_iso_iff {b : Weight t k} (hb : b.IsMinuscule) :
    Nonempty (a.minusculeModule ha ≅ b.minusculeModule hb) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    by_contra h
    exact (Simple.mono_isIso_iff_nonzero e.hom).mp e.isIso_hom
      (a.minuscule_hom_eq_zero ha hb h e.hom)
  · rintro rfl
    exact ⟨Iso.refl _⟩

end Weight
end CatLib.WZW
