/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:47:04 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.OrbitBound
public import CatLib.TensorCategory.Factorization.TranslateProjective

/-! # Equality in the orbit bound implies projectivity on the whole orbit -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory
open scoped Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 690000
universe l v
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j]
    [Fintype (SimpleClass A)] [Fintype (SimpleClass C)]
local notation "P" => SimpleProjectiveCovers.choose k A
local notation "Q" => SimpleProjectiveCovers.choose k C
local notation "w" => pairWeight (k := k) i j

omit [Fintype (SimpleClass A)] [Fintype (SimpleClass C)] in
/-- Projectivity at the unit propagates to every subquotient of a product. -/
theorem projective_on_orbit
    (pairs : ∀ (U : A) [Projective U] (V : C) [Projective V], Projective (i.obj U ⊗ j.obj V))
    {Z : B} (z : Orbit (k := k) i j Z)
    (U : A) [Projective U] (V : C) [Projective V] :
    Projective ((i.obj U ⊗ Z) ⊗ j.obj V) := by
  obtain ⟨X,Y,f,hf⟩ := orbit_quotient k i j z
  obtain ⟨L,M,T,q,a,b,hq,stable⟩ := stable_pair_cover k i j Z
  refine projective_of_translate k i j a b ?_ U V
  let := TensorFunctor.colimits k (F := i)
  let := TensorFunctor.colimits k (F := j)
  have := hq.epi
  have := hq.projective
  let r := i.map (Projective.π X) ⊗ₘ j.map (Projective.π Y)
  have : Epi r := MultiringCategory.epi_tensorHom k _ _
  let G := tensorLeft (i.obj L) ⋙ tensorRight (j.obj M)
  let e := pair_translate k i j L (Projective.over X) (Projective.over Y) M
  let g := e.hom ≫ G.map (r ≫ f)
  have : Epi (G.map (r ≫ f)) := by
    have := MultiringCategory.epi_tensorHom k (𝟙 (i.obj L)) (r ≫ f)
    change Epi ((i.obj L ◁ (r ≫ f)) ▷ j.obj M)
    simpa only [id_tensorHom,tensorHom_id] using
      MultiringCategory.epi_tensorHom k (𝟙 (i.obj L) ⊗ₘ (r ≫ f)) (𝟙 (j.obj M))
  have : Epi g := by unfold g;infer_instance
  obtain ⟨s,eq⟩ := stable_pair_factor k i j q stable _ _ (Projective.factorThru q g)
  have sg : s ≫ g = 𝟙 _ := by
    apply (cancel_epi q).mp
    rw [← Category.assoc,eq,Projective.factorThru_comp,Category.comp_id]
  have := projective_tensor_left L (Projective.over X)
  have := projective_tensor_right (Projective.over Y) M
  exact @Retract.projective _ _ _ _ ⟨s,g,sg⟩ (pairs _ _)

variable [Fintype (SimpleClass B)]

theorem orbit_projective_of_eq (eq : globalFPDim k A * globalFPDim k C =
    orbitDim (k := k) i j * w (𝟙_ B)) {Z : B} (z : Orbit (k := k) i j Z)
    (U : A) [Projective U] (V : C) [Projective V] :
    Projective ((i.obj U ⊗ Z) ⊗ j.obj V) := by
  refine projective_on_orbit ?_ z U V
  intro L hL M hM
  have := RingCategory.simpleUnit (C := A) k
  have := RingCategory.simpleUnit (C := C) k
  let x := SimpleClass.of (𝟙_ A)
  let y := SimpleClass.of (𝟙_ C)
  have a := fpDim_of_nonzero k (((P).isCover x).indecomposable k).1
  have b := fpDim_of_nonzero k (((Q).isCover y).indecomposable k).1
  let e (X : A) (Y : C) := tensorIso (ρ_ (i.obj X)) (Iso.refl (j.obj Y))
  exact Projective.of_iso (e L M) (projective_of_translate k i j a b
    (Projective.of_iso (e _ _).symm (orbit_bound.2 eq x y)) L M)

end CatLib.FiniteFactorization
