/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 17:50:03 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExteriorComposition

/-! # Rank-one generators for the exterior comparison -/

@[expose] public section
noncomputable section
namespace CatLib.MixedRankOne
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped CategoryTheory.Prod TensorProduct MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
set_option backward.isDefEq.respectTransparency false
variable {k : Type l} [Field k] {A M W L Q : Type*}
    [Category.{v} A] [Category.{v} M] [Category.{v} W]
    [Category.{v} L] [Category.{v} Q] [FiniteTensorCategory k A]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian W] [Linear k W] [FiniteAbelianCategory k W]
    [Abelian L] [Linear k L] [FiniteAbelianCategory k L]
    [Abelian Q] [Linear k Q] [FiniteAbelianCategory k Q]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction A W] [LinearModuleCategory A W k]
    {V : DeligneTensorProduct.{v,max (v+1) l} k L M W}

local notation "R" => RightExactModuleFunctor A M W k
local notation "D" => RightExactModuleFunctor A M M k
section
variable {P : M} {Z : W} {F : RightExactModuleFunctor A M W k}
    {u : Z ⟶ F.obj.toFunctor.obj P}

omit [LinearModuleCategory A M k] [LinearModuleCategory A W k] [FiniteAbelianCategory k M] [FiniteAbelianCategory k W] in
theorem Represents.transport (h : Represents P Z F u) {Z' : W} {F' : R}
    (z : Z' ≅ Z) (e : F ≅ F') :
    Represents P Z' F' (z.hom ≫ u ≫ e.hom.hom.hom.app P) := by
  intro H
  have g := (z.symm.homCongr (Iso.refl (H.obj.toFunctor.obj P))).bijective.comp
    ((h H).comp (e.symm.homCongr (Iso.refl H)).bijective)
  convert g using 1
  funext f
  change (_ ≫ _ ≫ _) ≫ _ = z.hom ≫
    (u ≫ e.hom.hom.hom.app P ≫ f.hom.hom.app P ≫ 𝟙 _) ≫ 𝟙 _
  simp only [Category.assoc,Category.comp_id]

def Represents.equiv (h : Represents P Z F u) (H : R) :
    (F ⟶ H) ≃ₗ[k] (Z ⟶ H.obj.toFunctor.obj P) :=
  LinearEquiv.ofBijective
    ((Linear.leftComp k (H.obj.toFunctor.obj P) u).comp
      ((evaluation k A W P).mapLinearMap k)) (h H)
end

variable (G : Q ≌ RightExactModuleFunctor A M M k)

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k Q] [FiniteAbelianCategory k W] [Abelian Q] [Linear k Q] in
/-- A representing object can be chosen inside any model of the
endomorphism category, uniformly under postcomposition. -/
theorem choose_rank (ex : IsExactModuleAction A M) (P Z : M) :
    ∃ (q : Q) (u : Z ⟶ (G.functor.obj q).obj.toFunctor.obj P),
      Represents P Z (G.functor.obj q) u ∧
      ∀ J : R, Represents P (J.obj.toFunctor.obj Z)
        ((postcompose M J).obj (G.functor.obj q)) (J.obj.toFunctor.map u) := by
  let c := orbitRightAdjointData k ex P
  let Y := orbitModuleFunctor (C := A) k Z
  let F := (precompose M c.1).obj Y
  let q := G.inverse.obj F
  let e : F ≅ G.functor.obj q := (G.counitIso.app F).symm
  refine ⟨q,_,(represents c.2 Y).transport (λₗ[A] Z).symm e,?_⟩
  intro J
  rw [Functor.map_comp,Functor.map_comp]
  exact (represents_post c.2 Y J).transport (J.obj.toFunctor.mapIso (λₗ[A] Z).symm)
    ((postcompose M J).mapIso e)

namespace ExteriorAction

variable (h : ExteriorAction A V) [G.functor.Linear k]
    {P Z : M} {q : Q} {u : Z ⟶ (G.functor.obj q).obj.toFunctor.obj P}
    (r : Represents P Z (G.functor.obj q) u)
    (t : ∀ J : RightExactModuleFunctor A M W k, Represents P (J.obj.toFunctor.obj Z)
      ((postcompose M J).obj (G.functor.obj q)) (J.obj.toFunctor.map u))

def endEquiv (x : L) :
    ((q ⟶ q) ⊗[k] (x ⟶ x)) ≃ₗ[k] ((h.exterior G).obj (q,x) ⟶ (h.exterior G).obj (q,x)) := by
  let := RightExactModuleFunctor.abelian k A M M
  let : G.functor.Additive := Functor.additive_of_preserves_binary_products _
  let g : (q ⟶ q) ≃ₗ[k] (G.functor.obj q ⟶ G.functor.obj q) :=
    LinearEquiv.ofBijective (G.functor.mapLinearMap k)
      ⟨G.functor.map_injective,G.functor.map_surjective⟩
  exact (TensorProduct.comm k _ _).trans <|
    (TensorProduct.congr (LinearEquiv.refl k _) (g.trans (r.equiv (G.functor.obj q)))).trans <|
      (V.exteriorHomEquiv x x Z ((G.functor.obj q).obj.toFunctor.obj P)).trans (t (h.inclusion.obj x) |>.equiv ((h.exterior G).obj (q,x))).symm

omit [FiniteAbelianCategory k W] [FiniteAbelianCategory k L] [FiniteAbelianCategory k Q] in
theorem endEquiv_tmul (x : L) (f : q ⟶ q) (g : x ⟶ x) :
    h.endEquiv G r t x (f ⊗ₜ[k] g) = (h.exterior G).map (f ×ₘ g) := by
  unfold endEquiv
  rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_eq,TensorProduct.comm_tmul,TensorProduct.congr_tmul,
    V.exteriorHomEquiv_tmul]
  change V.tensor.obj.map (g ×ₘ (u ≫ (G.functor.map f).hom.hom.app P)) =
    V.tensor.obj.map (𝟙 x ×ₘ u) ≫ ((h.exterior G).map (f ×ₘ g)).hom.hom.app P
  rw [h.exterior_map,← V.tensor.obj.map_comp]
  simp

/-- The exterior equivalence for module functors. The only requirement
on W as an A-module is compatibility with the exterior product. -/
theorem comparison {U : Type*} [Category.{v} U] [Abelian U] [Linear k U]
    [FiniteAbelianCategory k U] (S : DeligneTensorProduct.{v,max (v+1) l} k Q L U)
    (ex : IsExactModuleAction A M) :
    ∃ e : U ≌ R, e.functor.Linear k ∧ Nonempty (S.tensor.obj ⋙ e.functor ≅ h.exterior G) := by
  let := RightExactModuleFunctor.abelian k A M W
  let := RightExactModuleFunctor.finiteAbelian k A M W
  let := RightExactModuleFunctor.abelian k A M M
  let : G.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨P,_,p⟩ := FiniteAbelianCategory.exists_projective_separator (C := M) k
  obtain ⟨x,_,s⟩ := FiniteAbelianCategory.exists_projective_separator (C := L) k
  obtain ⟨q,u,r,t⟩ := choose_rank (W := W) G ex P P
  let : Projective q := (G.map_projective_iff q).mp (r.projective ex)
  have gen : IsSeparator q := by
    apply (Preadditive.isSeparator_iff _).mpr
    intro X Y f hf
    apply G.functor.map_injective
    rw [Functor.map_zero]
    apply (Preadditive.isSeparator_iff _).mp (r.separator p p)
    intro a
    obtain ⟨b,rfl⟩ := G.functor.map_surjective a
    rw [← G.functor.map_comp,hf,Functor.map_zero]
  let := V.projective x P
  let : Projective ((h.inclusion.obj x).obj.toFunctor.obj P) :=
    inferInstanceAs (Projective (V.tensor.obj.obj (x,P)))
  let : Projective ((h.pairing G ex).obj.obj (q,x)) := (t (h.inclusion.obj x)).projective ex
  have z := (t (h.inclusion.obj x)).separator p (V.isSeparator x P s p)
  let := faithful_evaluation k W (A := A) p
  let : LocallySmall.{v} R := locallySmall_of_faithful (evaluation k A W P)
  exact S.recognize gen s (h.pairing G ex) z (h.endEquiv G r t x) (h.endEquiv_tmul G r t x)

end ExteriorAction

end CatLib.MixedRankOne
