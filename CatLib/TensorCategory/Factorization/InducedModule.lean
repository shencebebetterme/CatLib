/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 18:18:55 +08:00
-/
module

public import CatLib.TensorCategory.Factorization.ModuleProduct
public import CatLib.TensorCategory.RelativeSequence.BaseChange

/-! # Transitivity of the induced module category -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightModules FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped MonoidalLeftAction CategoryTheory.Prod TensorProduct
set_option maxRecDepth 4000
set_option maxHeartbeats 950000
universe u v l
open ModuleInternalHom
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {A C : Type*} {B : Type (u+1)}
    [Category.{u} A] [Category.{u} C] [Category.{u} B]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C] [FiniteTensorCategory k B]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {j : C ⥤ B} [j.Monoidal] [j.Additive] [IsTensorFunctor k j] (R : Mon C)

local notation "RM" => RightModules R.X
local notation "S" => j.mapMon.obj R
set_option quotPrecheck false
local notation "W" => RightModules (S).X
local notation "I" => laxImage j R

variable [IsAlgClosed k] [i.Full] [j.Full] (h : Exact (k := k) i j)

omit [IsAlgClosed k] in
/-- Cancel a nonzero translate of the source of a generator. -/
theorem cancel_translate {N : Type*} [Category.{u} N] [Abelian N] [Linear k N]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    {Y : B} (hy : ¬ IsZero Y) {X V : N} (p : X ⟶ Y ⊙ₗ V) [Epi p] :
    ∃ f : (Yᘁ : B) ⊙ₗ X ⟶ V, Epi f := by
  let := RingCategory.simpleUnit (C := B) k
  let := (coevaluation_mono_evaluation_epi Y (Yᘁ)
    (fun h => hy ((IsZero.iff_id_eq_zero Y).mpr h))).2
  let := (actionLeft_exact (M := N) (Yᘁ)).2
  let q := (actionRight B V).map (ε_ Y (Yᘁ))
  exact ⟨(actionLeft N (Yᘁ)).map p ≫ (αₗ _ _ _).inv ≫ q ≫ (λₗ[B] V).hom,by
    unfold q
    infer_instance⟩

include h in
/-- Base change of a transitive module along an exact factorization is
transitive, even when the first factor is nonsemisimple. -/
theorem Exact.module_transitive (t : TransitiveAction C (RM)) : TransitiveAction B (W) := by
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k R.X
  let := RightModules.finiteAbelian_of_preservesFiniteColimits k (S).X
  let := Bimodule.linearModuleCategory k R
  let := Bimodule.linearModuleCategory k (S)
  let T := h.moduleProduct i j R
  have : LocallyFinite k (W) := inferInstance
  intro X hx Y
  obtain ⟨z,p,ep⟩ := (LocallyFinite.finite_length (k := k) (C := W) X).exists_epi_simple hx
  obtain ⟨⟨y,m⟩,rfl⟩ := T.exteriorSimpleEquiv.surjective z
  obtain ⟨⟨Z,n⟩,q,eq⟩ := T.exists_epi_from_exterior (LocallyFinite.finite_length (k := k) (C := W) Y)
  let p' : X ⟶ i.obj y.rep ⊙ₗ (I).obj m.rep := p ≫ (T.exteriorSimpleRepIso (y,m)).hom
  have : Epi p' := by unfold p'; infer_instance
  have nz : ¬ IsZero (i.obj y.rep) := fun z =>
    id_nonzero y.rep (i.map_injective (by rw [i.map_id,i.map_zero]; exact z.eq_of_src _ _))
  obtain ⟨a,ea⟩ := cancel_translate (k := k) nz p'
  obtain ⟨U,b,eb⟩ := (generator_iff_composition_factors k (ModuleWeight.exact k t) m.rep).mpr
    (fun s => t _ (Simple.not_isZero _) s.rep) n
  let := (image_exact j R).2
  let := (actionLeft_exact (M := W) (j.obj U)).2
  let := (actionLeft_exact (M := W) (i.obj Z)).2
  let c := (actionLeft (W) (j.obj U)).map a ≫ (imageAction j R U m.rep).hom ≫ (I).map b
  have : Epi c := by unfold c; infer_instance
  let g := (actionLeft (W) (i.obj Z)).map ((αₗ _ _ _).hom ≫ c)
  refine ⟨i.obj Z ⊗ (j.obj U ⊗ ((i.obj y.rep)ᘁ : B)),_,𝟙 _,
    (αₗ _ _ X).hom ≫ g ≫ q,inferInstance,?_⟩
  unfold g
  infer_instance

end CatLib.FiniteFactorization
