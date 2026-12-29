/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:45:16 +08:00
-/
module

public import CatLib.FusionCategory.FSymbol.Balancing
public import CatLib.FusionCategory.FSymbol.Numbering
public import CatLib.TensorCategory.Semisimple.GradingCharacter
public import CatLib.TensorCategory.TwistScalar.Properties

/-! # Realizing balanced twists from trivalent coefficients

A nonzero scalar on each simple object gives a natural automorphism of
the identity. The channel equations characterize when this automorphism
satisfies the tensor identity, first on simple pairs and then on all
objects by additivity. -/

@[expose] public section
noncomputable section
namespace FSymbol.Realization
open CategoryTheory MonoidalCategory CatLib TensorCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {k S : Type*} [Field k] [Fintype S] {N : S → S → S → Prop}
    {C : Type*} [Category* C] [FusionCategory k C] [BraidedCategory C]
    (P : Realization k C N) (p : P.Generates)

/-- Scalar balancing equations, one for every allowed channel. -/
def Balanced (d : S → k) : Prop :=
  ∀ a b c, N a b c → d c = (P.rSymbol a b c * P.rSymbol b a c) * (d a * d b)

private theorem right_natural (θ : 𝟭 C ≅ 𝟭 C) {X Y Z : C} (f : Y ⟶ Z) :
    X ◁ f ≫ (doubleBraiding X Z).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Z) =
      (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Y) ≫ X ◁ f := by
  rw [← Category.assoc,← doubleBraiding_naturality_right,Category.assoc]
  simpa only [Functor.id_map,Functor.id_obj,whiskerLeft_comp_tensorHom,
    tensorHom_comp_whiskerLeft] using congrArg (fun z => (doubleBraiding X Y).hom ≫ (θ.hom.app X ⊗ₘ z))
      (θ.hom.naturality f)

private theorem left_natural (θ : 𝟭 C ≅ 𝟭 C) {X Y Z : C} (f : X ⟶ Y) :
    f ▷ Z ≫ (doubleBraiding Y Z).hom ≫ (θ.hom.app Y ⊗ₘ θ.hom.app Z) =
      (doubleBraiding X Z).hom ≫ (θ.hom.app X ⊗ₘ θ.hom.app Z) ≫ f ▷ Z := by
  rw [doubleBraiding_naturality_left_assoc]
  simpa only [Functor.id_map,Functor.id_obj,whiskerRight_comp_tensorHom,
    tensorHom_comp_whiskerRight] using congrArg (fun z => (doubleBraiding X Z).hom ≫ (z ⊗ₘ θ.hom.app Z))
      (θ.hom.naturality f)

include p in
theorem isTwist_of_balanced {d : S → k} (h : P.Balanced d) (θ : 𝟭 C ≅ 𝟭 C)
    (app : ∀ a, θ.hom.app (P.X a) = d a • 𝟙 (P.X a)) : IsTwist θ := by
  have nat {X Y : C} (f : X ⟶ Y) : f ≫ θ.hom.app Y = θ.hom.app X ≫ f := θ.hom.naturality f
  have pair (a b : S) : θ.hom.app (P.X a ⊗ P.X b) =
      (doubleBraiding (P.X a) (P.X b)).hom ≫ (θ.hom.app (P.X a) ⊗ₘ θ.hom.app (P.X b)) := by
    erw [← Category.id_comp (θ.hom.app _),← Category.id_comp ((doubleBraiding _ _).hom ≫ _),
      ← P.sum_w_v,Preadditive.sum_comp,Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Category.assoc,Category.assoc]
    by_cases ok : N a b c
    · erw [nat (P.v a b c),app,app,app,← Category.assoc (P.v a b c),
        P.v_doubleBraiding,h a b c ok]
      simp only [Functor.id_obj,tensorHom_def,MonoidalLinear.smul_whiskerRight,
        MonoidalLinear.whiskerLeft_smul,id_whiskerRight,whiskerLeft_id,Linear.smul_comp,
        Linear.comp_smul,Category.comp_id,Category.id_comp,smul_smul,mul_assoc,mul_comm]
    simp [P.v_eq_zero _ _ _ ok]
  have left (a : S) (Y : C) : θ.hom.app (P.X a ⊗ Y) =
      (doubleBraiding (P.X a) Y).hom ≫ (θ.hom.app (P.X a) ⊗ₘ θ.hom.app Y) := by
    apply p.map_ext (tensorLeft (P.X a))
    intro b i
    change P.X a ◁ i ≫ _ = P.X a ◁ i ≫ _
    erw [nat (P.X a ◁ i),pair,right_natural,Category.assoc]
  intro X Y
  apply p.map_ext (tensorRight Y)
  intro a i
  change i ▷ Y ≫ _ = i ▷ Y ≫ _
  erw [nat (i ▷ Y),left,left_natural,Category.assoc]

variable [IsAlgClosed k]

/-- The twist read in the realization, without changing the representatives. -/
def twist (t : BraidingTwist C) (a : S) := twistScalar k t.θ (P.X a)

include p

theorem twist_app (t : BraidingTwist C) (a : S) :
    t.θ.hom.app (P.X a) = P.twist t a • 𝟙 (P.X a) := by
  have := P.simple p a
  exact (twistScalar_smul_id k t.θ (split_of_isAlgClosed C k _)).symm

theorem twist_ne_zero (t : BraidingTwist C) (a : S) : P.twist t a ≠ 0 := by
  have := P.simple p a
  exact twistScalar_ne_zero k t.θ (split_of_isAlgClosed C k (P.X a))

theorem balanced_twist (t : BraidingTwist C) : P.Balanced (P.twist t) :=
  fun _ _ _ n => P.balancing t.tensor (P.twist t) (P.twist_app p t) n

theorem twist_injective : Function.Injective P.twist := by
  intro s t e
  have h : s.θ = t.θ := by
    apply Iso.ext
    apply NatTrans.ext
    funext X
    apply p.map_ext (𝟭 C)
    intro a i
    rw [s.θ.hom.naturality i,t.θ.hom.naturality i,P.twist_app p,P.twist_app p,e]
  cases s
  cases t
  congr

/-- A solution on the labels determines exactly one balancing on C. -/
theorem existsUnique_twist {d : S → k} (nz : ∀ a, d a ≠ 0) (h : P.Balanced d) :
    ∃! t : BraidingTwist C, P.twist t = d := by
  let j := P.classes p
  let z (i : SimpleClass C) := Units.mk0 (d (j.symm i)) (nz _)
  let θ := CatLib.Semisimple.isoOfSimpleComponents k (split_of_isAlgClosed C k)
    (IsMultifusionCategory.semisimple (k:=k)) (𝟭 C) (𝟭 C)
    (fun i => TensorIdentityAut.scalarIso k (z i) i.rep)
  have scalar (a : S) : twistScalar k θ (P.X a) = d a := by
    rw [← twistScalar_eq_of_iso k θ (P.repIso p a),twistScalar]
    unfold θ
    rw [CatLib.Semisimple.isoOfSimpleComponents_hom_app]
    change endScalar k (d (j.symm (j a)) • 𝟙 (j a).rep) = _
    rw [endScalar_smul_id k (id_nonzero _),Equiv.symm_apply_apply]
  have app (a : S) : θ.hom.app (P.X a) = d a • 𝟙 (P.X a) := by
    have := P.simple p a
    rw [← scalar,twistScalar_smul_id k θ (split_of_isAlgClosed C k _)]
  let t : BraidingTwist C := ⟨θ,P.isTwist_of_balanced p h θ app⟩
  have e : P.twist t = d := funext scalar
  exact ⟨t,e,fun _ ht => P.twist_injective p (ht.trans e.symm)⟩

end FSymbol.Realization
