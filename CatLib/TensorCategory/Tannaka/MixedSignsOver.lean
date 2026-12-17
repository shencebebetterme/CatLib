/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:54:23 +08:00
-/
module

public import CatLib.TensorCategory.Tannaka.MixedScalars
public import CatLib.TensorCategory.Tannaka.SuperResidue
public import CatLib.TensorCategory.Tannaka.SignedReduction

/-! # The signed mixed algebra over a field extension

Over a nontrivial field extension the coefficient is additive, but
generally only ground-field linear, in its first variable. The two
Koszul signs still imply the same exchange law on homogeneous coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.MatrixCoefficient
open CategoryTheory Limits MonoidalCategory Module Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
namespace Mixed
open Tannaka Functor.OplaxMonoidal

universe u
variable {K : Type u} [Field K] {C : Type*} [Category* C] [MonoidalCategory C]
    (F G : C ⥤ ModuleCat.{u} K) [F.Monoidal] [G.Monoidal] [HasColimit (mixedDual F G)]
    [EssentiallySmall.{u} C] [Abelian C] [PreservesFiniteLimits F] [F.Additive] [G.Additive]
variable {k : Type*} [Field k] [Algebra k K] [Linear k C] [NeZero (2 : K)]
    [BraidedCategory C] {F G} {z : TensorAut F} {t : TensorAut G}
    (hF : IsSuperFiberFunctorOver k F z) (hG : IsSuperFiberFunctorOver k G t)

omit [EssentiallySmall.{u} C] [PreservesFiniteLimits F] [F.Additive] [NeZero (2 : K)] in
include hF in
theorem square_over (X : C) :
    z.asIso.hom.hom.app X ≫ z.asIso.hom.hom.app X = 𝟙 _ :=
  congrArg (fun g : TensorAut F => g.asIso.hom.hom.app X) hF.square

/-- The coefficient of a pair of homogeneous elements. -/
def entryOver (z : TensorAut F) (t : TensorAut G) (X : C) (i j : Bool)
    (x : F.obj X) (φ : Dual K (G.obj X)) :=
  mixedCoeff F G X ((part z X i).hom x) (φ.comp (part t X j).hom)

omit [Linear k C] [BraidedCategory C] [NeZero (2 : K)] in
theorem mixedCoeff_neg {X : C} (x : F.obj X) (φ : Dual K (G.obj X)) :
    mixedCoeff F G X (-x) φ = -mixedCoeff F G X x φ := by
  have h (r : K) : mixedCoeff F G X (r • x) φ = _ := (source_mul F G r X x φ).symm
  have e : sourceElem F G (-1) = -1 := by
    change source F G (-1) = -1
    rw [map_neg,map_one]
  simpa [e] using h (-1)

include hF hG in
theorem exchange_over {X Y : C} (x : F.obj X) (φ : Dual K (G.obj X))
    (y : F.obj Y) (ψ : Dual K (G.obj Y)) (i j p q : Bool) :
    entryOver z t X i j x φ * entryOver z t Y p q y ψ =
      if (i && p) = (j && q) then entryOver z t Y p q y ψ * entryOver z t X i j x φ
      else -(entryOver z t Y p q y ψ * entryOver z t X i j x φ) := by
  have e := mixedCoeff_map F G (β_ X Y).hom
    (tensorVector F X Y ((part z X i).hom x) ((part z Y p).hom y))
    (tensorForm G Y X (ψ.comp (part t Y q).hom) (φ.comp (part t X j).hom))
  have v := congrArg ((part z X i ⊗ₘ part z Y p) ≫ ·) (hF.braided X Y)
  unfold part at v
  rw [← Category.assoc,← Category.assoc,← Category.assoc,
    slice_sign (square_over hF X) (square_over hF Y)] at v
  have vector :
      (F.map (β_ X Y).hom).hom (tensorVector F X Y ((part z X i).hom x) ((part z Y p).hom y)) =
      if i && p then -tensorVector F Y X ((part z Y p).hom y) ((part z X i).hom x)
      else tensorVector F Y X ((part z Y p).hom y) ((part z X i).hom x) := by
    split <;> rename_i h
    · rw [ite_eq_left h, Preadditive.neg_comp, Preadditive.neg_comp] at v
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom v) (x ⊗ₜ[K] y)
    · rw [ite_eq_right h] at v
      exact DFunLike.congr_fun (congrArg ModuleCat.Hom.hom v) (x ⊗ₜ[K] y)
  have eq : G.map (β_ X Y).hom ≫ δ G Y X =
      δ G X Y ≫ Parity.sign K (t.asIso.hom.hom.app X) (t.asIso.hom.hom.app Y) ≫
        (β_ (G.obj X) (G.obj Y)).hom := by
    apply (cancel_epi (μ G X Y)).mp
    rw [← Category.assoc,hG.braided,Category.assoc,Functor.Monoidal.μ_δ,
      Category.comp_id,Functor.Monoidal.μ_δ_assoc]
  have covector : (G.map (β_ X Y).hom).hom.dualMap
      (tensorForm G Y X (ψ.comp (part t Y q).hom) (φ.comp (part t X j).hom)) =
      if j && q then -tensorForm G X Y (φ.comp (part t X j).hom) (ψ.comp (part t Y q).hom)
      else tensorForm G X Y (φ.comp (part t X j).hom) (ψ.comp (part t Y q).hom) := by
    simp only [tensorForm_eq]
    apply LinearMap.ext
    intro w
    change FiniteDual.pair _ _ ((G.map (β_ X Y).hom ≫ δ G Y X).hom w) = _
    rw [eq,ModuleCat.comp_apply,ModuleCat.comp_apply,pair_flip,pair_comp,← ModuleCat.comp_apply,
      part,part,sign_slice (square_over hG X) (square_over hG Y)]
    split <;> simp only [LinearMap.neg_apply,LinearMap.comp_apply,pair_comp,
      ModuleCat.hom_neg,map_neg] <;> rfl
  rw [vector, covector] at e
  simp only [entryOver, coeff_mul]
  cases hi : i && p <;> cases hj : j && q <;>
    simp only [hi,hj,Bool.false_eq_true,↓reduceIte,Bool.true_eq_false,
      map_neg,mixedCoeff_neg] at e ⊢ <;> solve
      | exact e.symm
      | simpa using e.symm
      | simpa using congrArg Neg.neg e.symm

/-- Mixed coefficients for arbitrary extension-valued super fiber functors. -/
def signedOver : SignedCoefficients (Mixed F G) where
  part i j := {a | ∃ X x φ, a = entryOver z t X i j x φ}
  induction P one add a := by
    obtain ⟨X,x,φ,rfl⟩ := exists_coeff F G a
    have v : (part z X false).hom x + (part z X true).hom x = x :=
      DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (slice_sum (z.asIso.hom.hom.app X))) x
    have d : φ.comp (part t X false).hom + φ.comp (part t X true).hom = φ := by
      rw [← LinearMap.comp_add]
      exact congrArg (fun f : G.obj X ⟶ G.obj X => φ.comp f.hom)
        (slice_sum (t.asIso.hom.hom.app X))
    rw [← v,← d,mixedCoeff_add,map_add,map_add]
    exact add _ _ (add _ _ (one false false _ ⟨X,x,φ,rfl⟩) (one false true _ ⟨X,x,φ,rfl⟩))
      (add _ _ (one true false _ ⟨X,x,φ,rfl⟩) (one true true _ ⟨X,x,φ,rfl⟩))
  swap := by
    rintro i j p q _ _ ⟨X,x,φ,rfl⟩ ⟨Y,y,ψ,rfl⟩
    exact exchange_over hF hG x φ y ψ i j p q

end Mixed
end CatLib.MatrixCoefficient
