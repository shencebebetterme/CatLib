/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:50:52 +08:00
-/
module

public import CatLib.FusionCategory.FusionChannels.Semilinear
public import CatLib.FusionCategory.FusionMultiplicity.Specialization
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.TensorCategory.Functor.Equivalence.Laws

/-! # Galois specialization of recoupling matrices as scalar conjugation

Semilinear coordinates on the homogeneous fibers intertwine scalar
multiplication and matrix specialization. The tensorator acts channel by
channel. Its associativity is exactly the entrywise specialization of F.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory FusionChannels FusionChannels.Semilinear TensorCategory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {k I : Type} {M : Type} [Field k] [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (σ : k ≃+* k)
local notation "H" => Semilinear.functor (I := I) σ

namespace Galois

private theorem single {J : Type*} [DecidableEq J] {V : J → Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module k (V j)]
    (w : ∀ j, V j ≃ₛₗ[(σ : k →+* k)] V j) (j : J) (x : V j) :
    coordinates σ w (Pi.single j x) = Pi.single j (w j x) := by
  funext l
  change w l ((Pi.single j x : ∀ j, V j) l) = _
  by_cases h : l = j
  · subst l
    simp
  · rw [Pi.single_eq_of_ne h,Pi.single_eq_of_ne h,map_zero]

def channels (X Y : GradedVec k I) (c : I) :
    Fiber (N.tensor X Y) c ≃ₛₗ[(σ : k →+* k)] Fiber (N.tensor X Y) c :=
  coordinates σ (V := fun p : N.Inputs c => Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1)
    fun p => TensorProduct.congr (coefficients σ X p.val.1) (coefficients σ Y p.val.2.1)

theorem channels_pure (X Y : GradedVec k I) (a b c : I) (m : M) (x : Fiber X a) (y : Fiber Y b) :
    channels N σ X Y c (N.pure X Y a b c m x y) =
      N.pure X Y a b c m (coefficients σ X a x) (coefficients σ Y b y) := by
  by_cases h : N.allows a b c m
  · rw [pure,dite_eq_left h]
    exact single σ (V := fun p : N.Inputs c => Fiber X p.val.1 ⊗[k] Fiber Y p.val.2.1)
      (fun p => TensorProduct.congr (coefficients σ X p.val.1) (coefficients σ Y p.val.2.1))
      ⟨(a,b,m),h⟩ (x ⊗ₜ[k] y)
  · simp [pure,h]

def tensorLinear (X Y : GradedVec k I) (c : I) :
    Fiber (N.tensor X Y) c ≃ₗ[k] Fiber (N.tensor X Y) c :=
  (channels N σ X Y c).symm.trans (coefficients σ (N.tensor X Y) c)

def tensorIso (X Y : GradedVec k I) :
    N.tensor X Y ≅ N.tensor X Y where
  hom := hom fun i => (tensorLinear N σ X Y i).toLinearMap
  inv := hom fun i => (tensorLinear N σ X Y i).symm.toLinearMap
  hom_inv_id := by
    apply hom_ext
    intro i
    apply LinearMap.ext
    intro x
    rw [component_comp,component_id]
    exact (tensorLinear N σ X Y i).symm_apply_apply x
  inv_hom_id := by
    apply hom_ext
    intro i
    apply LinearMap.ext
    intro x
    rw [component_comp,component_id]
    exact (tensorLinear N σ X Y i).apply_symm_apply x

theorem tensorIso_pure (X Y : GradedVec k I) (a b c : I) (m : M) (x : Fiber X a) (y : Fiber Y b) :
    component (tensorIso N σ X Y).hom c
      (N.pure X Y a b c m (coefficients σ X a x) (coefficients σ Y b y)) =
      coefficients σ (N.tensor X Y) c (N.pure X Y a b c m x y) := by
  rw [← channels_pure]
  exact congrArg (coefficients σ (N.tensor X Y) c) ((channels N σ X Y c).symm_apply_apply _)


theorem tensorIso_natural {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom ((H).map f) ((H).map g) ≫ (tensorIso N σ X' Y').hom =
      (tensorIso N σ X Y).hom ≫ (H).map (N.tensorHom f g) := by
  apply N.tensor_hom_ext
  intro a b c i x y
  obtain ⟨x,rfl⟩ := (coefficients σ X a).surjective x
  obtain ⟨y,rfl⟩ := (coefficients σ Y b).surjective y
  simp only [component_comp,tensorHom_pure,Semilinear.map_apply]
  change component (tensorIso N σ X' Y').hom c (N.pure X' Y' a b c i _ _) =
    component ((H).map (N.tensorHom f g)) c (component (tensorIso N σ X Y).hom c
      (N.pure X Y a b c i _ _))
  rw [tensorIso_pure, tensorIso_pure, Semilinear.map_apply, tensorHom_pure]

variable {N}
theorem tensorIso_assoc (A : N.Recoupling k) (X Y Z : GradedVec k I) :
    N.tensorHom (tensorIso N σ X Y).hom (𝟙 Z) ≫
      (tensorIso N σ (N.tensor X Y) Z).hom ≫ (H).map (assocHom A X Y Z) =
    assocHom (A.map σ.toRingHom) X Y Z ≫ N.tensorHom (𝟙 X) (tensorIso N σ Y Z).hom ≫
      (tensorIso N σ X (N.tensor Y Z)).hom := by
  apply N.leftTriple_hom_ext
  intro a b c d e i j x y z
  obtain ⟨x,rfl⟩ := (coefficients σ X a).surjective x
  obtain ⟨y,rfl⟩ := (coefficients σ Y b).surjective y
  obtain ⟨z,rfl⟩ := (coefficients σ Z c).surjective z
  simp only [component_comp,tensorHom_pure,component_id,tensorIso_pure,
    assocHom_pure,map_sum,map_smulₛₗ]
  refine (Semilinear.map_apply σ (assocHom A X Y Z) d (N.pure _ _ e c d j
    (N.pure X Y a b e i x y) z)).trans ?_
  rw [assocHom_pure, map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [map_smulₛₗ]
  exact congrArg (fun v : Fiber (N.tensor X (N.tensor Y Z)) d => σ (A.F a b c d (e,i,j) p) • v)
    (tensorIso_pure N σ X (N.tensor Y Z) a p.1 d p.2.2 x (N.pure Y Z b c p.1 p.2.1 y z)).symm

end Galois

variable {N}
theorem Recoupling.conjugate_equivalent (A : N.Recoupling k) [RigidCategory A.Space] :
    letI := FusionCategory.ofExisting k A.Space
    letI := conjugateLinear (C := A.Space) σ
    IsTensorEquivalent k A.Space (A.map σ.toRingHom).Space := by
  let F : A.Space ⥤ (A.map σ.toRingHom).Space := H
  let : F.IsEquivalence := inferInstanceAs (H).IsEquivalence
  have m : Nonempty F.Monoidal := by
    refine nonempty_monoidal_of_associativity F (Iso.refl _) (Galois.tensorIso N σ) ?_ ?_
    · intro X Y X' Y' f g
      exact Galois.tensorIso_natural N σ f g
    · exact Galois.tensorIso_assoc σ A
  have l {X Y : GradedVec k I} (f : X ⟶ Y) (r : k) :
      (H).map (σ.symm r • f) = r • (H).map f := by
    rw [Semilinear.map_smul,σ.apply_symm_apply]
  let := FusionCategory.ofExisting k A.Space
  let : Linear k A.Space := conjugateLinear σ
  let : F.Additive := F.additive_of_preserves_binary_products
  let : F.Linear k := ⟨fun f r => l f r⟩
  exact ⟨F,m.some,IsFaithfulExactLinear.of_isEquivalence F,inferInstance⟩

end CatLib.FusionMultiplicity.Rules
