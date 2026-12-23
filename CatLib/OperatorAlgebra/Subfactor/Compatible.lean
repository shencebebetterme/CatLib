/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:39:52 +08:00
-/
module

public import CatLib.OperatorAlgebra.Subfactor.Adjoints
public import CatLib.OperatorAlgebra.Subfactor.Powers

/-! # Orthogonal frames respecting the right action on tensor powers -/

@[expose] public section
noncomputable section
namespace CatLib.Subfactor
open CategoryTheory Category ModuleEilenbergWatts MonoidalCategory
open scoped ModuleCat Classical Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 880000
variable {N M : Type} [CStarAlgebra N] [CStarAlgebra M]
    {X Y : CentralBimodule ℂ N}

structure Compatible (X : CentralBimodule ℂ N) (D : Frame X.V) : Prop where
  orth : D.Orthogonal
  right (a : N) : D.Adj D (X.action (.op a)).asHom (X.action (.op (star a))).asHom

theorem Compatible.adjoint {D : Frame X.V} {E : Frame Y.V}
    (d : Compatible X D) (e : Compatible Y E) (f : X ⟶ Y) :
    ∃ g : Y ⟶ X, D.Adj E f.hom g.hom := by
  obtain ⟨g,h⟩ := d.orth.adjoint e.orth f.hom
  refine ⟨⟨g,?_⟩,h⟩
  intro a
  have t := (d.right (star a.unop)).comp h
  have u := h.comp (e.right (star a.unop))
  rw [star_star,f.comm] at t
  rw [star_star] at u
  exact u.unique t

theorem Compatible.unit (N : Type) [CStarAlgebra N] :
    Compatible (𝟙_ (CentralBimodule ℂ N)) (Frame.unit N) := by
  constructor
  · intro i j
    exact star_one N
  · intro a
    unfold Frame.Adj
    ext i j
    change star (1 * a) = 1 * star a
    rw [one_mul,one_mul]

namespace Basis
variable {P : Inclusion N M} (B : Basis P)

theorem rightAdj (a : N) :
    B.frame.Adj B.frame (P.rightMul a) (P.rightMul (star a)) := by
  unfold Frame.Adj
  ext i j
  change star (P.E (P.ι 1 * B.b j * P.ι a * star (B.b i))) =
    P.E (P.ι 1 * B.b i * P.ι (star a) * star (B.b j))
  simp only [map_one,one_mul,← P.adjoint,star_mul,star_star,map_star,mul_assoc]

@[reassoc] theorem block {U V : ModuleCat.{0} N} (D : Frame U) (E : Frame V)
    (f : U ⟶ V) (i : Fin D.size) (j : Fin E.size) :
    B.coefficientIso.hom ≫ P.action.map (D.q i) ≫ P.action.map f ≫
      P.action.map (E.p j) ≫ B.coefficientIso.inv =
    P.rightMul (D.entries E f i j) := by
  rw [← assoc (P.action.map f),← assoc (P.action.map (D.q i)),← Functor.map_comp,
    ← Functor.map_comp]
  have h := P.coefficient_comm (D.entries E f i j)
  have v : (regularEnd N (.op (D.entries E f i j))).asHom = D.q i ≫ f ≫ E.p j :=
    (elementEquiv (regular N)).apply_symm_apply (D.q i ≫ f ≫ E.p j)
  rw [v] at h
  apply (cancel_mono B.coefficientIso.hom).mp
  simp only [assoc,Iso.inv_hom_id,comp_id]
  exact h.symm

theorem action_adj {U V : ModuleCat.{0} N} {D : Frame U} {E : Frame V}
    {f : U ⟶ V} {g : V ⟶ U} (h : D.Adj E f g) :
    (B.frameAction D).Adj (B.frameAction E) (P.action.map f) (P.action.map g) := by
  let a := (Fintype.equivFin (Σ _ : Fin D.size, Fin B.size)).symm
  let b := (Fintype.equivFin (Σ _ : Fin E.size, Fin B.size)).symm
  unfold Frame.Adj at *
  ext i j
  let u := a j
  let v := b i
  have w := B.rightAdj (D.entries E f u.1 v.1)
  have t : star (D.entries E f u.1 v.1) = E.entries D g v.1 u.1 :=
    congrFun (congrFun h v.1) u.1
  rw [t] at w
  change star (((B.frame.q u.2 ≫ B.coefficientIso.hom ≫ P.action.map (D.q u.1)) ≫
      P.action.map f ≫ (P.action.map (E.p v.1) ≫ B.coefficientIso.inv) ≫ B.frame.p v.2).hom 1) =
    (((B.frame.q v.2 ≫ B.coefficientIso.hom ≫ P.action.map (E.q v.1)) ≫
      P.action.map g ≫ (P.action.map (D.p u.1) ≫ B.coefficientIso.inv) ≫ B.frame.p u.2).hom 1)
  simp only [assoc]
  erw [B.block_assoc D E f u.1 v.1,B.block_assoc E D g v.1 u.1]
  exact congrFun (congrFun (show _ = _ from w) v.2) u.2

theorem actionIso_comm (Y : CentralBimodule ℂ N) (a : Nᵐᵒᵖ) :
    ((B.canonical ⊗ Y).action a).asHom ≫ (B.actionIso Y).hom =
    (B.actionIso Y).hom ≫ P.action.map (Y.action a).asHom := by
  let J := evaluation ℂ N
  let H := (tensorFunctor ℂ N).obj Y
  let u := ModuleEilenbergWatts.coefficient Y
  let v := whiskerLeftIso B.canonical u ≪≫ Functor.Monoidal.μIso J B.functor H
  change _ ≫ v.hom.hom ≫ P.action.map u.inv.hom =
    (v.hom.hom ≫ P.action.map u.inv.hom) ≫ _
  rw [v.hom.comm_assoc,assoc,← Functor.map_comp]
  change v.hom.hom ≫ P.action.map ((J.obj H).action a).asHom ≫ P.action.map u.inv.hom = _
  rw [← Functor.map_comp,u.inv.comm]

theorem power_compatible (n : ℕ) :
    Compatible (tensorPowerObject B.canonical n) (B.powerFrame n) := by
  induction n with
  | zero => exact Compatible.unit N
  | succ n ih =>
    let Y := tensorPowerObject B.canonical n
    let D := B.powerFrame n
    let E := B.frameAction D
    let u := B.actionIso Y
    have w (a : N) :
        u.inv ≫ ((B.canonical ⊗ Y).action (.op a)).asHom ≫ u.hom =
          P.action.map (Y.action (.op a)).asHom := by
      rw [B.actionIso_comm,u.inv_hom_id_assoc]
    change Compatible (B.canonical ⊗ Y) (ofRetract E (Retract.ofIso u))
    constructor
    · have h := B.action_adj ((D.orthogonal_iff).mp ih.orth)
      rw [P.action.map_id] at h
      have t := E.orthogonal_iff.mpr h
      intro i j
      change star (((E.q i ≫ u.inv) ≫ u.hom ≫ E.p j).hom 1) =
        (((E.q j ≫ u.inv) ≫ u.hom ≫ E.p i).hom 1)
      rw [assoc,assoc,u.inv_hom_id_assoc,u.inv_hom_id_assoc]
      exact t i j
    · intro a
      have h := B.action_adj (ih.right a)
      unfold Frame.Adj at *
      ext i j
      change star (((E.q j ≫ u.inv) ≫ ((B.canonical ⊗ Y).action (.op a)).asHom ≫
          u.hom ≫ E.p i).hom 1) = (((E.q i ≫ u.inv) ≫
          ((B.canonical ⊗ Y).action (.op (star a))).asHom ≫ u.hom ≫ E.p j).hom 1)
      simp only [assoc]
      erw [reassoc_of% (w a),reassoc_of% (w (star a))]
      exact congrFun (congrFun h i) j

end Basis
end CatLib.Subfactor
