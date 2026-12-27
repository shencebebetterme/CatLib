/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:33:25 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.ProbeRelations
public import CatLib.CategoryTheory.Abelian.BilinearGeneratorExtension

/-! # Probes represented by a right exact bilinear functor

On a projective pair of generators impose naturality for a finite spanning
set of endomorphisms. The resulting probe classifies natural families and
continues to do so after right exact linear postcomposition.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R964 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits Functor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
universe v u
variable {k : Type*} [Field k] {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]

/-- A universal natural family for R, stable under linear right exact postcomposition. -/
def IsRightExactProbe {I : Type*} [Category* I] (R : I ⥤ M)
    (W : RightExactLinearFunctor k M M) (e : R ⟶ R ⋙ W.obj) : Prop :=
  ∀ {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
    (S G : RightExactLinearFunctor k M N) (t : R ⋙ S.obj ⟶ R ⋙ G.obj),
    ∃! a : W.obj ⋙ S.obj ⟶ G.obj,
      ∀ x, S.obj.map (e.app x) ≫ a.app (R.obj x) = t.app x

theorem IsRightExactProbe.hom_ext {I : Type*} [Category* I] {R : I ⥤ M}
    {W : RightExactLinearFunctor k M M} {e : R ⟶ R ⋙ W.obj}
    (h : IsRightExactProbe.{v,u} R W e) {N : Type u} [Category.{v} N] [Abelian N] [Linear k N]
    (S G : RightExactLinearFunctor k M N) (f g : W.obj ⋙ S.obj ⟶ G.obj)
    (H : ∀ x, S.obj.map (e.app x) ≫ f.app (R.obj x) = S.obj.map (e.app x) ≫ g.app (R.obj x)) :
    f = g := by
  let t : R ⋙ S.obj ⟶ R ⋙ G.obj := whiskerRight e S.obj ≫ whiskerLeft R g
  exact (h S G t).unique H (fun _ => rfl)

namespace RightExactBilinearFunctor
open ProjectiveEvaluation
variable {A B : Type*} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] [Linear k A] [Linear k B]
    [LocallyFinite k M] (R : RightExactBilinearFunctor k A B M)

private theorem equivariant {P : M} [Projective P] {n : ℕ} (r : Fin n → (P ⟶ P))
    (x : P ⟶ P) (h : x ∈ Submodule.span k (Set.range r)) :
    x ≫ element k P r = element k P r ≫ (quotient k P r).obj.map x := by
  let W := (quotient k P r).obj
  let : W.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (quotient k P r).property.1
  let : W.Linear k := (quotient k P r).property.2
  change _ = _ ≫ W.map x
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i,rfl⟩ := ha
    exact element_comm k P r i
  | zero => simp
  | add _ _ _ _ hx hy => rw [Preadditive.add_comp, hx, hy, W.map_add, Preadditive.comp_add]
  | smul r _ _ hx => rw [Linear.smul_comp, hx, Functor.map_smul, Linear.comp_smul]

variable {a : A} {b : B} (p : GeneratesByFiniteSums a) (q : GeneratesByFiniteSums b)
    [Projective a] [Projective b] [Projective (R.obj.obj (a,b))]

include p q in
theorem exists_probe :
    ∃ (W : RightExactLinearFunctor k M M) (e : R.obj ⟶ R.obj ⋙ W.obj), IsRightExactProbe.{v,u} R.obj W e := by
  let P := R.obj.obj (a,b)
  let s := Set.range (fun f : (a,b) ⟶ (a,b) => R.obj.map f)
  obtain ⟨s', hs', hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := k) s).mp
    (IsNoetherian.noetherian _)
  obtain ⟨n, r, hr⟩ := s'.finite_toSet.fin_embedding
  rw [← hr] at hs hs'
  let W := quotient k P r
  obtain ⟨e, he, -⟩ := existsUnique_natTrans_on_pair (F := R)
    (G := (deligneRestriction k M R).obj W) p q (element k P r) (by
      intro x y
      apply equivariant
      rw [← hs]
      exact Submodule.subset_span ⟨_,rfl⟩)
  refine ⟨W, e, ?_⟩
  intro N _ _ _ S G t
  have h (i : Fin n) : S.obj.map (r i) ≫ t.app (a,b) = t.app (a,b) ≫ G.obj.map (r i) := by
    obtain ⟨f, hf⟩ := hs' ⟨i,rfl⟩
    change R.obj.map f = r i at hf
    rw [← hf]
    exact t.naturality f
  obtain ⟨d, hd, uniq⟩ := post_descent k P S r G _ h
  refine ⟨d, ?_, ?_⟩
  · let z : R.obj ⋙ S.obj ⟶ R.obj ⋙ G.obj := whiskerRight e S.obj ≫ whiskerLeft R.obj d
    have hz : z = t := by
      apply natTrans_ext_on_pair (F := (deligneRestriction k N R).obj S)
        (G := (deligneRestriction k N R).obj G) p q
      change S.obj.map (e.app (a,b)) ≫ d.app P = _
      rw [he]
      exact hd
    intro x
    exact congrArg (fun e => e.app x) hz
  intro d' hd'
  apply uniq
  rw [← he]
  exact hd' (a,b)

end RightExactBilinearFunctor
end CatLib
