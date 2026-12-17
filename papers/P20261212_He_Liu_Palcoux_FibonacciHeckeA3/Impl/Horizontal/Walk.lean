/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.System
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Horizontal.R2Check

/-! # The first simple horizontal summand at depth two -/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification.Horizontal
open CategoryTheory Connection Flat
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C]
    {V : Vertex → C} {X Y G Z : C ⥤ C}
    {χ : G ⋙ X ≅ X ⋙ G} {ψ : G ⋙ Y ≅ Y ⋙ G} {ζ : G ⋙ Z ≅ Z ⋙ G}
    {d e m : Size} {g : Vertical V G edge} {A : Table d} {B : Table e} {T : Table m}

/-- The horizontal translation has these crossing matrices, extended by
zero away from genuine squares. -/
def Carries (g : Vertical V G edge) (χ : G ⋙ X ≅ X ⋙ G) (T : Table m) : Prop :=
  ∃ h : Connection.Horizontal V X m, ∃ c : Crossing ℂ h g χ, Realizes T c

theorem Stage.next [X.Additive] [Y.Additive] [Y.Linear ℂ] [G.Additive] [G.Linear ℂ]
    (S : Stage A B T) (s : Basis ℂ V) (a : Carries g χ A) (b : Carries g ψ B)
    (sp : ∀ x y, S.Split x y) (tests : ∀ p q, S.Test p q)
    (source : ∀ x y, 0 < S.f x y → x < 7 ∨ 21 ≤ x)
    (support : T.Supported) {w : Vertex} (W : Endpoint V w (joinIso χ ψ) ζ)
    (single : ∀ y, m 0 y = if y = w then 1 else 0) : Carries g ζ T := by
  obtain ⟨h,c,ca⟩ := a
  obtain ⟨l,p,cb⟩ := b
  exact S.summand s ca cb sp tests source support single W.iso W.lift

theorem Forward.support : Forward.table.Supported := by
  unfold Forward.table Forward.blocksD Forward.blocksE
  apply Table.supported

theorem Backward.support : Backward.table.Supported := by
  unfold Backward.table Backward.blocksD Backward.blocksE
  apply Table.supported

theorem R2.support : R2.table.Supported := by
  unfold R2.table R2.blocksD R2.blocksE
  apply Table.supported

namespace System
variable (P : System g)

theorem forward : Carries g (P.κ 14) Forward.table := by
  refine ⟨P.hA,P.cA,realizes_of_edges Forward.support _ ?_⟩
  intro x y v z xv yz
  rw [Forward.table_D xv yz, Forward.table_E xv yz]
  exact P.cellsA x y v z xv yz

theorem backward : Carries g P.β Backward.table := by
  refine ⟨P.hB,P.cB,realizes_of_edges Backward.support _ ?_⟩
  intro x y v z xv yz
  rw [Backward.table_D xv yz,Backward.table_E xv yz]
  exact P.cellsB x y v z xv yz

variable [G.Additive] [G.Linear ℂ]

theorem depth_two : Carries g (P.κ 2) R2.table := by
  let := P.add 14
  let := P.bAdd
  let := P.bLin
  exact R2.stage.next P.basis P.forward P.backward R2.split R2.tests R2.source
    R2.support P.to2 (by decide +kernel)

end System

end CatLib.MoritaClassification.Horizontal
