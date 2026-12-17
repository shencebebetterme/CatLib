/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:11:06 +08:00
-/
module

public import CatLib.TensorCategory.Module.MultifusionSandwich
public import CatLib.TensorCategory.Module.HochschildMultifusionAlgebra
public import CatLib.CategoryTheory.Abelian.DeligneHom
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.Module.CanonicalAlgebraDeligne

/-! # Internal Hom of the regular bimodule in exterior coordinates (EGNO 9.2.1) -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits Module
open scoped MonoidalLeftAction TensorProduct
set_option backward.isDefEq.respectTransparency false
universe u
attribute [local instance] MultifusionCategory.reverseTensor
variable (k : Type u) [Field k] [IsAlgClosed k] {C E : Type (u+1)}
  [Category.{u} C] [Category.{u} E] [MultifusionCategory k C] [MultifusionCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  (T : DeligneTensorProduct.{u,u+1} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
  (r : RegularEnvelopingAction T.tensor.obj)
attribute [local instance] Abelian.hasFiniteBiproducts FiniteAbelianCategory.finite_simples Fintype.ofFinite
local notation "J" => T.tensor.obj

private def homToSum {B : Type*} [Category.{u} B] [Abelian B] [Linear k B]
    {I : Type*} [Finite I] (U : B) (L : I → B) :
    (U ⟶ ⨁ L) ≃ₗ[k] (∀ i, U ⟶ L i) where
  toFun f i := f ≫ biproduct.π L i
  invFun := biproduct.lift
  left_inv f := by apply biproduct.hom_ext; simp
  right_inv f := by funext i; simp
  map_add' f g := by funext i; simp
  map_smul' a f := by funext i; simp

/-- The exterior summands of the internal Hom from V to W. The prefix duals
are the left adjoints for tensoring on the left. -/
abbrev internalHomSummand (V W : C) (i : SimpleClass C) : E :=
  (J).obj (i.rep, mop ((ᘁV : C) ⊗ ((ᘁi.rep : C) ⊗ W)))

omit [T.tensor.obj.Monoidal] in
theorem pureHom_finrank (V W : C) (i : SimpleClass C) (s : SimpleClass Cᴹᵒᵖ) :
    finrank k ((J).obj (i.rep,s.rep) ⟶ ⨁ internalHomSummand k T V W) =
      finrank k (unmop s.rep ⟶ (ᘁV : C) ⊗ ((ᘁi.rep : C) ⊗ W)) := by
  classical
  rw [(homToSum k _ _).finrank_eq, Module.finrank_pi_fintype]
  let Z (t : SimpleClass C) := (ᘁV : C) ⊗ ((ᘁt.rep : C) ⊗ W)
  have eq (t : SimpleClass C) :
      finrank k ((J).obj (i.rep,s.rep) ⟶ internalHomSummand k T V W t) =
        if i = t then finrank k (unmop s.rep ⟶ Z i) else 0 := by
    rw [← (T.homEquiv i.rep t.rep s.rep (mop (Z t))).finrank_eq, Module.finrank_tensorProduct]
    rw [finrank_hom_simple_simple k,← SimpleClass.of_eq_iff,SimpleClass.of_rep,SimpleClass.of_rep]
    by_cases e : i = t
    · subst t
      let e : (s.rep ⟶ mop (Z i)) ≃ₗ[k] (unmop s.rep ⟶ Z i) := {
        toFun := fun f => f.unmop
        invFun := fun f => f.mop
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      simpa only [ite_eq_left rfl,ite_true,one_mul] using e.finrank_eq
    · simp [e]
  simp only [eq]
  simp [Z]

/-- The exterior decomposition represents the actual internal Hom. This works
for multifusion categories as well as fusion categories. -/
def envelopingInternalHomIso (V W : C) {A : E} (h : ModuleInternalHom E V W A) :
    A ≅ ⨁ internalHomSummand k T V W := by
  classical
  let : (actionRight E V).Additive := Functor.additive_of_preserves_binary_products _
  let S := ⨁ internalHomSummand k T V W
  let μ (s : SimpleClass E) := finrank k (s.rep ⟶ A)
  have dims (s : SimpleClass E) : finrank k (s.rep ⟶ S) = μ s := by
    obtain ⟨⟨a,b⟩,hs⟩ := (DeligneTensorProduct.simpleEquiv (DeligneTensorProduct.labelEquiv k C)
      (DeligneTensorProduct.labelEquiv k Cᴹᵒᵖ) (split_of_isAlgClosed C k) (split_of_isAlgClosed Cᴹᵒᵖ k)
      (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)) T).surjective s
    let i := DeligneTensorProduct.labelEquiv k C a
    let j := DeligneTensorProduct.labelEquiv k Cᴹᵒᵖ b
    have p : s.rep ≅ (J).obj (i.rep,j.rep) := by
      subst s
      exact DeligneTensorProduct.simpleEquivRepIso (DeligneTensorProduct.labelEquiv k C)
        (DeligneTensorProduct.labelEquiv k Cᴹᵒᵖ) (split_of_isAlgClosed C k) (split_of_isAlgClosed Cᴹᵒᵖ k)
        (IsMultifusionCategory.semisimple (k := k)) (IsMultifusionCategory.semisimple (k := k)) T (a,b)
    let e := Linear.homCongr k p (Iso.refl A) ≪≫ₗ ModuleInternalHom.actingHomLinearEquiv k h _ ≪≫ₗ
      Linear.homCongr k (r.iso (i.rep,j.rep) V) (Iso.refl W) ≪≫ₗ
      Linear.homCongr k (α_ i.rep V (unmop j.rep)) (Iso.refl W) ≪≫ₗ
      tensorLeftHomLinearEquiv k _ (ᘁi.rep : C) i.rep _ ≪≫ₗ tensorLeftHomLinearEquiv k _ (ᘁV : C) V _
    exact (Linear.homCongr k p (Iso.refl S)).finrank_eq.trans ((pureHom_finrank k T V W i j).trans e.finrank_eq.symm)
  let dA := (IsMultifusionCategory.semisimple (k := k) A).isoSimpleBiproduct k μ
    (fun s => by simp [μ,finrank_endomorphism_simple_eq_one k])
  let dS := (IsMultifusionCategory.semisimple (k := k) S).isoSimpleBiproduct k μ
    (fun s => by simp [dims,finrank_endomorphism_simple_eq_one k])
  exact dA ≪≫ dS.symm

/-- The exterior sum itself, equipped with the universal property of [V,W]. -/
def envelopingInternalHomWitness (V W : C) :
    ModuleInternalHom E V W (⨁ internalHomSummand k T V W) := by
  let h := ModuleInternalHom.fusionWitness (C := E) k V W
  exact h.ofIsoObj (envelopingInternalHomIso k T r V W h).symm

section
variable (C)
attribute [local instance] DeligneTensorProduct.multifusionProductCategory multifusionAction multifusionLinearModule
local notation "Env" => DeligneTensorProduct.FusionProduct k C Cᴹᵒᵖ
local notation "P" => DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ

/-- EGNO 9.2.1 for the concrete Deligne product and its sandwich action,
over any algebraically closed field. -/
def multifusionEnvelopingInternalHom (V W : C) :
    ModuleInternalHom (Env) V W (⨁ internalHomSummand k (P) V W) :=
  envelopingInternalHomWitness k (P) (multifusionRegularEnvelopingAction k C) V W

end
end CatLib.InternalHochschild
