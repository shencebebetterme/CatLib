/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:27:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorCombs

/-! # Opening a tensor frame at any strict cut -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

variable {w : Adjustment s f} {u : X ≅ X}

variable [FiniteDimensional ℂ V] (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (p : PlaceContinuous κ.toRingHom ρ) (z : PentagonWord f)

include ht p z

theorem Opened.next (h : Opened ρ w L i u) (v : Y ≅ Y) (e : K.size = 1) (q : i < L.size) :
    Opened ρ w (L.join K) i (w.join u v) := by
  obtain ⟨A,B,U,W,x,y,b,rfl,rfl,m⟩ := h
  let a := α_ A B Y
  let l := whiskerRightIso b Y
  refine ⟨A,B ⊗ Y,U,W.join K,x,w.join y v,l ≪≫ a,rfl,?_,?_⟩
  · rw [Layout.pre_join,Layout.assoc,Layout.pre_pre]
    rfl
  have b' : U.size < U.size + W.size := q
  have eq : ((U.join W).pre F b.hom |>.join K).size = U.size+W.size+K.size := rfl
  rw [eq,e,split_more b',show U.size+W.size+1 = U.size+W.size+K.size by omega]
  apply Moves.trans (v := w.join (b ≪≫ w.join x y ≪≫ b.symm) v)
  · exact m.front w K v
  rw [Layout.pre_join,w.join_conjugate]
  have j : (l ≪≫ a) ≪≫ w.join x (w.join y v) ≪≫ (l ≪≫ a).symm =
      l ≪≫ (a ≪≫ w.join x (w.join y v) ≪≫ a.symm) ≪≫ l.symm := by
    apply Iso.ext
    simp
  rw [j]
  intro Z R
  exact Moves.pre (rotate t ht U W K p z w x y v) l R

theorem Comb.opened (h : Comb w L u) (q : i < L.size) : Opened ρ w L i u := by
  induction h with
  | start _ e => omega
  | @next X Y L K u v e h ih =>
    change i < L.size+K.size at q
    rcases (show i ≤ L.size by omega).eq_or_lt with rfl|k
    · exact last_cut ρ w L K u v e
    exact (ih k).next t ht p z v e k
end Cable


end CatLib.Frobenius.Growth
