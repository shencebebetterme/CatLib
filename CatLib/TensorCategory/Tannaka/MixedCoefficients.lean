/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:30:58 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.Homogeneous
public import CatLib.TensorCategory.Tannaka.SignedCoefficients

/-! # Super symmetry of the mixed matrix coefficients

The statements apply equally to a finite representing object or to a
coend description of the coefficients. Off-diagonal coefficients vanish
under every character, so characters always give even transformations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Tannaka
open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

universe w u v
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {F G : C ⥤ ModuleCat.{w} k} [F.Monoidal] [G.Monoidal] {A : Type*} [Ring A] [Algebra k A]

/-- A family of matrix coefficients `[X, x, φ]` satisfying the mixed coend
relations and additively spanning the coefficient algebra. -/
structure MixedCoefficients (F G : C ⥤ ModuleCat.{w} k) [F.Monoidal] [G.Monoidal]
    (A : Type*) [Ring A] [Algebra k A] where
  coeff : ∀ X, F.obj X →ₗ[k] Module.Dual k (G.obj X) →ₗ[k] A
  natural : ∀ {X Y} (f : X ⟶ Y) (x : F.obj X) (φ : Module.Dual k (G.obj Y)),
    coeff Y ((F.map f).hom x) φ = coeff X x (φ.comp (G.map f).hom)
  mul : ∀ {X Y} (x : F.obj X) (y : F.obj Y) (φ : Module.Dual k (G.obj X))
    (ψ : Module.Dual k (G.obj Y)), coeff X x φ * coeff Y y ψ =
      coeff (X ⊗ Y) ((μ F X Y).hom (x ⊗ₜ[k] y)) (copair (F := G) φ ψ)
  induction : ∀ P : A → Prop, (∀ X x φ, P (coeff X x φ)) →
    (∀ a b, P a → P b → P (a+b)) → ∀ a, P a

namespace MixedCoefficients
variable (c : MixedCoefficients F G A)
variable [NeZero (2 : k)] [Abelian C] [Linear k C] [BraidedCategory C]
  {z : TensorAut F} {t : TensorAut G} (hF : IsSuperFiberFunctor F z) (hG : IsSuperFiberFunctor G t)

/-- A homogeneous matrix coefficient of source parity `i` and target parity `j`. -/
def homogeneous (z : TensorAut F) (t : TensorAut G) (i j : Bool) (X : C)
    (x : F.obj X) (φ : Module.Dual k (G.obj X)) :=
  c.coeff X ((part z X i).hom x) (φ.comp (part t X j).hom)

omit [Abelian C] [Linear k C] [BraidedCategory C] in
theorem expand (z : TensorAut F) (t : TensorAut G) (X : C) (x : F.obj X)
    (φ : Module.Dual k (G.obj X)) :
    c.coeff X x φ =
      (c.homogeneous z t false false X x φ + c.homogeneous z t false true X x φ) +
      (c.homogeneous z t true false X x φ + c.homogeneous z t true true X x φ) := by
  have e : (part z X false).hom x + (part z X true).hom x = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))) x
  have d : φ.comp (part t X false).hom + φ.comp (part t X true).hom = φ := by
    rw [← LinearMap.comp_add]
    exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
      (slice_sum (t.asIso.hom.hom.app X))
  unfold homogeneous
  rw [← map_add, ← map_add, d, ← LinearMap.add_apply, ← map_add, e]

include hF hG in
theorem exchange {X Y : C} (x : F.obj X) (φ : Module.Dual k (G.obj X))
    (y : F.obj Y) (ψ : Module.Dual k (G.obj Y)) (i j p q : Bool) :
    c.homogeneous z t i j X x φ * c.homogeneous z t p q Y y ψ =
      if (i && p) = (j && q) then c.homogeneous z t p q Y y ψ * c.homogeneous z t i j X x φ
      else -(c.homogeneous z t p q Y y ψ * c.homogeneous z t i j X x φ) := by
  have e := c.natural (β_ X Y).hom
    ((μ F X Y).hom ((part z X i).hom x ⊗ₜ[k] (part z Y p).hom y))
    (copair (F := G) (ψ.comp (part t Y q).hom) (φ.comp (part t X j).hom))
  rw [hF.cross_vectors, hG.cross_covectors] at e
  unfold homogeneous
  simp only [c.mul]
  cases hi : i && p <;> cases hj : j && q <;>
    simp only [hi, hj, Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false,
      map_neg, LinearMap.neg_apply] at e ⊢ <;> solve
      | exact e.symm
      | simpa using e.symm
      | simpa using congrArg Neg.neg e.symm

/-- The two super symmetries impose precisely the two-sign exchange law. -/
def signed : SignedCoefficients A where
  part i j := {a | ∃ X x φ, a = c.homogeneous z t i j X x φ}
  induction P one add := by
    apply c.induction P _ add
    intro X x φ
    rw [c.expand z t]
    exact add _ _ (add _ _ (one _ _ _ ⟨X,x,φ,rfl⟩) (one _ _ _ ⟨X,x,φ,rfl⟩))
      (add _ _ (one _ _ _ ⟨X,x,φ,rfl⟩) (one _ _ _ ⟨X,x,φ,rfl⟩))
  swap := by
    rintro i j p q _ _ ⟨X,x,φ,rfl⟩ ⟨Y,y,ψ,rfl⟩
    exact c.exchange hF hG x φ y ψ i j p q

include hF hG in
theorem character_odd (χ : A →ₐ[k] k) (X : C) (x : F.obj X) (φ : Module.Dual k (G.obj X))
    {i j : Bool} (h : i ≠ j) : χ (c.homogeneous z t i j X x φ) = 0 := by
  have hsq := (c.signed hF hG).odd_square (k := k)
    (x := c.homogeneous z t i j X x φ) ⟨X,x,φ,rfl⟩ h
  apply mul_self_eq_zero.mp
  rw [← map_mul, hsq, map_zero]

include hF hG in
/-- Characters respect parity, in the sense of matrix coefficients. -/
theorem character_even (χ : A →ₐ[k] k) (X : C) (x : F.obj X) (φ : Module.Dual k (G.obj X)) :
    χ (c.coeff X ((z.asIso.hom.hom.app X).hom x) φ) =
    χ (c.coeff X x (φ.comp (t.asIso.hom.hom.app X).hom)) := by
  have e : (part z X false).hom x + (part z X true).hom x = x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))) x
  have e' : (part z X false).hom x - (part z X true).hom x = (z.asIso.hom.hom.app X).hom x :=
    DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_parity (z.asIso.hom.hom.app X))) x
  have d : φ.comp (part t X false).hom + φ.comp (part t X true).hom = φ := by
    rw [← LinearMap.comp_add]
    exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
      (slice_sum (t.asIso.hom.hom.app X))
  have d' : φ.comp (part t X false).hom - φ.comp (part t X true).hom =
      φ.comp (t.asIso.hom.hom.app X).hom := by
    rw [← LinearMap.comp_sub]
    exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
      (slice_parity (t.asIso.hom.hom.app X))
  have hp := c.character_odd hF hG χ X x φ Bool.false_ne_true
  have hq := c.character_odd hF hG χ X x φ (Ne.symm Bool.false_ne_true)
  unfold homogeneous at hp hq
  conv_lhs => rw [← e', ← d]
  conv_rhs => rw [← d', ← e]
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hp, hq,
    add_zero, zero_add, sub_zero, zero_sub]
  abel

end MixedCoefficients
end CatLib.Tannaka
