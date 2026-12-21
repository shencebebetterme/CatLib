/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:45:14 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Loewy
public import CatLib.CategoryTheory.Abelian.LoewyLength

/-! # Duality of the radical and socle filtrations -/

@[expose] public section
noncomputable section
namespace CatLib.Loewy
open CategoryTheory Limits Category ActionEnd
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable (k : Type*) [Field k] {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]

private theorem factors_cokernel {X Y : M} (S : Subobject Y) (a : X ⟶ Y) :
    S.Factors a ↔ a ≫ cokernel.π S.arrow = 0 := by
  constructor
  · intro e
    rw [← S.factorThru_arrow a e,assoc,cokernel.condition,comp_zero]
  intro e
  rw [← Abelian.monoLift_comp S.arrow a e]
  exact Subobject.factors_comp_arrow _

theorem factors_socle {X Y : M} {S : Subobject Y} (h : IsSocle S) (a : X ⟶ Y) :
    S.Factors a ↔ inc k X ≫ a = 0 := by
  constructor
  · intro e
    rw [← S.factorThru_arrow a e,← assoc,kills k (h.semisimple k),zero_comp]
  intro e
  have z : inc k X ≫ factorThruImage a = 0 :=
    (cancel_mono (image.ι a)).mp (by rw [assoc,image.fac,e,zero_comp])
  have r := (head_iff k (factorThruImage a)).mpr z
  obtain ⟨T,s,mx⟩ := (LocallyFinite.finite_length k Y).exists_greatest_semisimple
  have t : IsSocle T := by
    rw [← Subobject.mk_arrow T]
    apply IsFiniteSemisimple.isSocle_mk s
    intro U u
    rw [Subobject.mk_arrow]
    exact mx (IsFiniteSemisimple.of_simple _)
  have l : Subobject.mk (image.ι a) ≤ S := by
    rw [h.unique t]
    exact mx (r.of_iso (Subobject.underlyingIso _))
  apply Subobject.factors_of_le _ l
  exact ⟨factorThruImage a,image.fac a⟩

/-- The factorization test behind the capital-socle adjunction (6.6). -/
theorem factors_layer {X Y : M} {n : ℕ} {S : Subobject Y} (h : IsSocleLayer Y n S)
    (a : X ⟶ Y) : S.Factors a ↔ inclusion k n X ≫ a = 0 := by
  induction h generalizing X with
  | zero =>
    rw [Subobject.bot_factors_iff_zero]
    change _ ↔ 𝟙 X ≫ a = 0
    rw [id_comp]
  | @succ n R h T t ih =>
    rw [pullback_factors_iff,factors_socle k t,← assoc,← factors_cokernel,
      ih,← assoc]
    rfl

theorem stage_iff_socle (n : ℕ) (X : M) : stage k n X ↔ IsSocleLayer X n ⊤ := by
  rw [stage_iff]
  constructor
  · intro e
    obtain ⟨S,h⟩ := IsSocleLayer.exists_layer k X n
    have t : S = ⊤ := top_unique (Subobject.le_of_factors
      ((factors_layer k h _).mpr (by rw [← inclusion_natural,e,comp_zero])))
    exact t ▸ h
  intro h
  simpa using (factors_layer k h (𝟙 X)).mp (Subobject.top_factors _)

theorem stage_iff_length (n : ℕ) (X : M) : stage k n X ↔ loewyLength k X ≤ n :=
  ⟨fun h => loewyLength_le k ((stage_iff_socle k n X).mp h),
   fun e => monotone k e X ((stage_iff_socle k _ _).mpr (loewyLength_spec k _))⟩

theorem coradical (n : ℕ) :
    stage k (M := M) (n+1) = coradicalFiltration M n := by
  funext X
  exact propext ((stage_iff_length k _ _).trans
    (mem_coradicalFiltration_iff_loewyLength_le k X n).symm)

variable {Y : M} {n : ℕ} {S : Subobject Y} (h : IsSocleLayer Y n S)
include h in
theorem socle_mem : stage k n (S : M) := by
  rw [stage_iff,← cancel_mono S.arrow,zero_comp]
  exact (factors_layer k h _).mp S.factors_self

local notation "L" => stage k (M := M) n

include h in
theorem cap_factor {X : M} (f : (tau k L).obj.obj X ⟶ Y) :
    S.Factors ((quotient k L).hom.app X ≫ f) := by
  rw [factors_layer k h,← assoc,← inclusion_natural,(stage_iff k _ _).mp (tau_mem k L X),
    comp_zero,zero_comp]

/-- Formula (6.6). The comparison sends a morphism to the unique
factorization of its pullback along the capital quotient. -/
def capitalSocle (h : IsSocleLayer Y n S) (X : M) :
    ((tau k L).obj.obj X ⟶ Y) ≃ₗ[k] (X ⟶ (S : M)) := by
  let q : X ⟶ (tau k L).obj.obj X := (quotient k L).hom.app X
  let e : ((tau k L).obj.obj X ⟶ Y) →ₗ[k] (X ⟶ (S : M)) := {
    toFun f := S.factorThru (q ≫ f) (cap_factor k h f)
    map_add' f g := by
      apply (cancel_mono S.arrow).mp
      rw [Subobject.factorThru_arrow,Preadditive.add_comp,Subobject.factorThru_arrow,
        Subobject.factorThru_arrow,Preadditive.comp_add]
    map_smul' r f := by
      apply (cancel_mono S.arrow).mp
      change _ ≫ _ = (r • S.factorThru _ _) ≫ _
      rw [Subobject.factorThru_arrow,Linear.smul_comp,Subobject.factorThru_arrow,Linear.comp_smul] }
  apply LinearEquiv.ofBijective e
  have eq (f) : e f ≫ S.arrow = q ≫ f := S.factorThru_arrow _ (cap_factor k h f)
  constructor
  · intro f g a
    exact (cancel_epi q).mp (by rw [← eq,← eq,a])
  · intro g
    obtain ⟨u,hu⟩ := factors k L (socle_mem k h) g
    refine ⟨u ≫ S.arrow,(cancel_mono S.arrow).mp ?_⟩
    rw [eq,← assoc]
    exact congrArg (· ≫ S.arrow) hu

theorem capitalSocle_eq (h : IsSocleLayer Y n S) {X : M} (f : (tau k L).obj.obj X ⟶ Y) :
    capitalSocle k h X f ≫ S.arrow = (quotient k L).hom.app X ≫ f :=
  S.factorThru_arrow _ (cap_factor k h f)

end CatLib.Loewy
