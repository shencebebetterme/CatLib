/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:19:53 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.SuperEntry

/-! # Supercommutativity of the modified matrix-coefficient algebra -/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Tannaka Super
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

universe u
variable {k : Type u} [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [Linear k C] [BraidedCategory C]
    {F : C ⥤ ModuleCat.{u} k} [F.Monoidal] [HasCoend (bifunctor F)]
    {X Y : C} {z : TensorAut F} (h : IsSuperFiberFunctor F z)

local notation "Q" => Coend F

include h in
theorem superEntry_exchange (i j p q : Bool)
    (φ : Dual k (F.obj X)) (x : F.obj X) (ψ : Dual k (F.obj Y)) (y : F.obj Y) :
    superEntry z i j φ x * superEntry z p q ψ y =
      BoolSign.oriented ((i && p) ^^ (j && q)) (superEntry z p q ψ y * superEntry z i j φ x) := by
  let a := (part z X j).hom x
  let b := (part z Y q).hom y
  let f := φ.comp (part z X i).hom
  let g := ψ.comp (part z Y p).hom
  have l : ((F.map (β_ X Y).hom).hom.dualMap (tensorForm F Y X g f)) =
      BoolSign.oriented (i && p) (tensorForm F X Y f g) := by
    rw [tensorForm_eq,tensorForm_eq]
    exact h.cross_covectors φ ψ i p
  have r : (F.map (β_ X Y).hom).hom ((μ F X Y).hom (a ⊗ₜ[k] b)) =
      BoolSign.oriented (j && q) ((μ F Y X).hom (b ⊗ₜ[k] a)) := h.cross_vectors x y j q
  have w := relation F (β_ X Y).hom (tensorForm F Y X g f) ((μ F X Y).hom (a ⊗ₜ[k] b))
  rw [l,r] at w
  let m := (bilinear F (X ⊗ Y)).flip ((μ F X Y).hom (a ⊗ₜ[k] b))
  let n := bilinear F (Y ⊗ X) (tensorForm F Y X g f)
  change m (BoolSign.oriented (i && p) (tensorForm F X Y f g)) =
    n (BoolSign.oriented (j && q) ((μ F Y X).hom (b ⊗ₜ[k] a))) at w
  rw [sign_map,sign_map] at w
  have e := congrArg (BoolSign.oriented (i && p)) w
  rw [sign_sign,sign_sign,Bool.xor_self] at e
  unfold superEntry
  rw [coeff_mul_coeff,coeff_mul_coeff]
  exact e

variable [F.Additive] [∀ X, FiniteDimensional k (F.obj X)] [RightRigidCategory C]

local notation "Z" => parityCharacter h.square

theorem superMul_entry (i j p q : Bool)
    (φ : Dual k (F.obj X)) (x : F.obj X) (ψ : Dual k (F.obj Y)) (y : F.obj Y) :
    (Z).superMul (superEntry z i j φ x) (superEntry z p q ψ y) =
      BoolSign.oriented (p && (i ^^ j)) (superEntry z i j φ x * superEntry z p q ψ y) := by
  rw [(Z).superMul_of_degree (entry_degree h i j φ x),(entry_left h p q ψ y).power_apply]
  exact sign_map (LinearMap.mul k (Q) (superEntry z i j φ x)) _ _

theorem superEntry_comm (i j p q : Bool)
    (φ : Dual k (F.obj X)) (x : F.obj X) (ψ : Dual k (F.obj Y)) (y : F.obj Y) :
    (Z).superMul (superEntry z i j φ x) (superEntry z p q ψ y) =
      twist (Z).parity.toLinearMap (Z).parity.toLinearMap (Z).superMul.flip
        (superEntry z i j φ x) (superEntry z p q ψ y) := by
  rw [twist_apply (entry_degree h i j φ x),(entry_degree h p q ψ y).power_apply,sign_map,
    LinearMap.flip_apply,superMul_entry h,superMul_entry h,superEntry_exchange h,sign_sign,sign_sign]
  have e : ((p && (i ^^ j)) ^^ ((i && p) ^^ (j && q))) =
      (((p ^^ q) && (i ^^ j)) ^^ (i && (p ^^ q))) := by
    cases i <;> cases j <;> cases p <;> cases q <;> rfl
  rw [e]

theorem parityCharacter_supercommutative : (Z).Supercommutative := by
  have w (a b : Q) : (Z).superMul a b =
      twist (Z).parity.toLinearMap (Z).parity.toLinearMap (Z).superMul.flip a b := by
    induction a using entry_induction z with
    | add a b i j => simp only [map_add,LinearMap.add_apply,i,j]
    | entry X i j φ x =>
      induction b using entry_induction z with
      | add a b l m => simp only [map_add,l,m]
      | entry Y p q ψ y => exact superEntry_comm h i j p q φ x ψ y
  intro i j a b ha hb
  rw [w a b,twist_apply ha,hb.power_apply,sign_map,LinearMap.flip_apply,Bool.and_comm]

end CatLib.MatrixCoefficient
