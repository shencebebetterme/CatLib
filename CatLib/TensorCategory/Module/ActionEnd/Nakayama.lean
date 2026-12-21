/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:32:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.OnProbe
public import CatLib.TensorCategory.Module.ActionEnd.SecondAdjoint
public import CatLib.CategoryTheory.LinearAdjunction

/-! # Identifying the second right adjoint at the unit via projective duality -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory

/-- A right exact Nakayama functor is characterized by this duality on projectives. -/
structure NakayamaDuality {k : Type*} [Field k] {M : Type*} [Category* M] [Abelian M]
    [Linear k M] (N : RightExactLinearFunctor k M M) where
  dual (P : M) [Projective P] (X : M) : (X ⟶ N.obj.obj P) ≃ₗ[k] Module.Dual k (P ⟶ X)
  natural {P Q X Y : M} [Projective P] [Projective Q]
      (f : P ⟶ Q) (g : X ⟶ Y) (u : Y ⟶ N.obj.obj P) (v : Q ⟶ X) :
    dual Q X (g ≫ u ≫ N.obj.map f) v = dual P Y u (f ≫ v ≫ g)

namespace ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v
variable {k : Type v} [Field k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
local notation "A" => action k C M
local notation "U" => right k C M

open ProjectiveEvaluation ModuleInternalHom
variable {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    {P Q : M} [Projective P] [Projective Q] (d : Partner k P) (e : Partner k Q)

variable [IsAlgClosed k] (ex : IsExactModuleAction C M)
    (j : 𝟭 M ≅ Serre.relative h ex)

/-- Candidate for the Nakayama functor, with no choice of Serre trivialization. -/
def nakayama : RightExactLinearFunctor k M M :=
  (second k C M ex).obj (𝟙_ C)

local notation "N" => nakayama ex

def atPartner (X : M) : (X ⟶ d.obj) ≃ₗ[k] (X ⟶ (N).obj.obj P) :=
  (Linear.homCongr k (Iso.refl X) (j.app d.obj)).trans <|
    (serreDuality h (Serre.duality h ex) d.obj X).trans <|
    (Linear.homCongr k (onProbe h d X) (Iso.refl _)).trans <|
    (LinearAdjunction.homEquiv k (secondAdj k C M ex) (probe k P X) (𝟙_ C)).symm.trans
      (yonedaLinear k P X (N))

theorem atPartner_spec {X : M} (u : X ⟶ d.obj) :
    (onProbe h d X).hom ≫ ((secondAdj k C M ex).homEquiv (probe k P X) (𝟙_ C)).symm
        (extend (F := N) (atPartner h d ex j X u)) =
      Serre.pairing h ex d.obj X (u ≫ j.hom.app d.obj) := by
  let a := secondAdj k C M ex
  let w := serreDuality h (Serre.duality h ex) d.obj X ((𝟙 X ≫ u) ≫ j.hom.app d.obj)
  let z := a.homEquiv (probe k P X) (𝟙_ C) (((onProbe h d X).inv ≫ w) ≫ 𝟙 _)
  change _ ≫ (a.homEquiv _ _).symm (extend (F := N) (column k P X ≫ z.hom.app P)) = _
  have t : extend (F := N) (column k P X ≫ z.hom.app P) = z :=
    probe_ext (column_extend _)
  rw [t]
  unfold z w
  rw [Equiv.symm_apply_apply,comp_id,Iso.hom_inv_id_assoc,id_comp,Serre.duality_eq]

theorem atPartner_natural {X Y : M} (f : P ⟶ Q) (g : X ⟶ Y) (u : Y ⟶ d.obj) :
    atPartner h e ex j X (g ≫ u ≫ d.move e f) =
      g ≫ atPartner h d ex j Y u ≫ (N).obj.map f := by
  let a := secondAdj k C M ex
  let F := probe k Q X
  let T := probe k P Y
  let b := (yonedaLinear k Q X (N)).symm
  apply b.injective
  apply (a.homEquiv F (𝟙_ C)).symm.injective
  apply (cancel_epi (onProbe h e X).hom).mp
  change _ ≫ (a.homEquiv F (𝟙_ C)).symm (extend (F := N) _) =
    _ ≫ (a.homEquiv F (𝟙_ C)).symm (extend (F := N) (g ≫ _ ≫ (N).obj.map f))
  rw [← change_extend,a.homEquiv_naturality_left_symm,← assoc _ ((U).map _) _,
    onProbe_natural,assoc,assoc,atPartner_spec,atPartner_spec]
  have p : d.move e f ≫ j.hom.app e.obj =
      j.hom.app d.obj ≫ Serre.map h ex (d.move e f) := j.hom.naturality _
  rw [assoc,assoc,p,← assoc u,Serre.pairing_post,Serre.pairing_pre]
  have r : (functor (h e.obj)).map g ≫ precompose (h d.obj _) (h e.obj _) (d.move e f) =
      precompose (h d.obj _) (h e.obj _) (d.move e f) ≫ (functor (h d.obj)).map g :=
    ((integrand h (𝟭 M)).map (d.move e f).op).naturality g
  rw [← assoc,r,assoc]

def nakayamaDuality (j : 𝟭 M ≅ Serre.relative h ex) : NakayamaDuality (nakayama ex) := by
  let D (P : M) [Projective P] := (exists_partner k P).some
  refine { dual := fun P _ X => (atPartner h (D P) ex j X).symm.trans ((D P).dual X)
           natural := ?_ }
  intro P Q X Y _ _ f g u v
  obtain ⟨w,rfl⟩ := (atPartner h (D P) ex j Y).surjective u
  rw [← atPartner_natural h (D P) (D Q)]
  simp only [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  rw [Partner.natural,Partner.move_dual]

end ActionEnd
end CatLib
