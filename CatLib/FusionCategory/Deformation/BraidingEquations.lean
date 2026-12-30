/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 14:27:16 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.BraidingCoordinates

/-! # Polynomial equations for associators and braidings

The associator equations are pulled back along the first coordinate
projection. Two matrix products and the two hexagons account for all
remaining equations. Each inner summation ranges over actual slots.
-/

@[expose] public section
noncomputable section
universe z
namespace CatLib.FusionMultiplicity.Rules

variable {I U : Type z} {M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M)

/-- The finite index set for associativity, crossing inverses and hexagons. -/
abbrev SymbolEquation :=
  AssociatorEquation I M ⊕
  (Σ a b c : I, N.Slot a b c × N.Slot a b c) ⊕
  (Σ a b c : I, N.Slot b a c × N.Slot b a c) ⊕
  (Σ a b c d e g : I, N.Slot a b e × N.Slot e c d × N.Slot c a g × N.Slot b g d) ⊕
  (Σ a b c d f g : I, N.Slot b c f × N.Slot a f d × N.Slot c a g × N.Slot g b d)

variable {R S : Type z} [CommRing R] [CommRing S]

/-- Residuals of the two associator matrices and the two crossing matrices. -/
def symbolResidual (v : N.SymbolCoordinate U → R) : N.SymbolEquation → R
  | .inl e => N.associatorResidual (v ∘ Sum.inl) e
  | .inr (.inl ⟨a,b,c,i,j⟩) =>
    (∑ m : N.Slot b a c, v (N.rCoord a b c i m) * v (N.invRCoord a b c m j)) -
      if i = j then 1 else 0
  | .inr (.inr (.inl ⟨a,b,c,i,j⟩)) =>
    (∑ m : N.Slot a b c, v (N.invRCoord a b c i m) * v (N.rCoord a b c m j)) -
      if i = j then 1 else 0
  | .inr (.inr (.inr (.inl ⟨a,b,c,d,e,g,i,j,n,o⟩))) =>
    (∑ f : I, ∑ u : N.Slot b c f, ∑ w : N.Slot a f d, ∑ m : N.Slot f a d,
      v (N.fCoord a b c d (e,i,j) (f,u,w)) * v (N.rCoord a f d w m) *
        v (N.fCoord b c a d (f,u,m) (g,n,o))) -
    ∑ p : N.Slot b a e, ∑ q : N.Slot a c g,
      v (N.rCoord a b e i p) * v (N.fCoord b a c d (e,p,j) (g,q,o)) * v (N.rCoord a c g q n)
  | .inr (.inr (.inr (.inr ⟨a,b,c,d,f,g,u,w,n,o⟩))) =>
    (∑ e : I, ∑ i : N.Slot a b e, ∑ j : N.Slot e c d, ∑ m : N.Slot c e d,
      v (N.gCoord a b c d (e,i,j) (f,u,w)) * v (N.rCoord e c d j m) *
        v (N.gCoord c a b d (g,n,o) (e,i,m))) -
    ∑ p : N.Slot c b f, ∑ q : N.Slot a c g,
      v (N.rCoord b c f u p) * v (N.gCoord a c b d (g,q,o) (f,p,w)) * v (N.rCoord a c g q n)

theorem map_symbolResidual (f : R →+* S) (v : N.SymbolCoordinate U → R)
    (e : N.SymbolEquation) :
    f (N.symbolResidual v e) = N.symbolResidual (f ∘ v) e := by
  rcases e with e | ⟨a,b,c,i,j⟩ | ⟨a,b,c,i,j⟩ |
    ⟨a,b,c,d,e,g,i,j,n,o⟩ | ⟨a,b,c,d,f',g,u,w,n,o⟩
  · exact N.map_associatorResidual f (v ∘ Sum.inl) e
  all_goals simp only [symbolResidual, map_sub, map_sum, map_mul, apply_ite f, map_one,
    map_zero, Function.comp_apply]

variable {k : Type z} [Field k]

@[simp] theorem symbolResidual_symbolPoint (A : N.Recoupling k) (B : BraidingSymbols A)
    (x : U → k) (e : N.SymbolEquation) : N.symbolResidual (N.symbolPoint A B x) e = 0 := by
  rcases e with e | ⟨a,b,c,i,j⟩ | ⟨a,b,c,i,j⟩ |
    ⟨a,b,c,d,e,g,i,j,n,o⟩ | ⟨a,b,c,d,f,g,u,w,n,o⟩
  · exact A.residual_coordinates e
  · apply sub_eq_zero.mpr
    have h := congrFun (congrFun (B.mul_inv a b c) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  · apply sub_eq_zero.mpr
    have h := congrFun (congrFun (B.inv_mul a b c) i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    exact h
  · exact sub_eq_zero.mpr (B.hexagon_forward a b c d e g i j n o)
  · exact sub_eq_zero.mpr (B.hexagon_reverse a b c d f g u w n o)


/-- Simultaneous solutions recover both a recoupling and an actual braiding on it,
with all auxiliary coordinates left unchanged. -/
theorem symbolResidual_eq_zero_iff (v : N.SymbolCoordinate U → k) :
    (∀ e, N.symbolResidual v e = 0) ↔
      ∃ (A : N.Recoupling k) (B : BraidingSymbols A) (x : U → k), N.symbolPoint A B x = v := by
  refine ⟨fun h => ?_, ?_⟩
  · have ha : ∀ e, N.associatorResidual (v ∘ Sum.inl) e = 0 := fun e => h (.inl e)
    let A := N.recouplingOfSolution (v ∘ Sum.inl) ha
    let B : BraidingSymbols A := {
      R := fun a b c => Matrix.of fun i j => v (N.rCoord a b c i j)
      invR := fun a b c => Matrix.of fun i j => v (N.invRCoord a b c i j)
      mul_inv := fun a b c => by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact sub_eq_zero.mp (h (.inr (.inl ⟨a,b,c,i,j⟩)))
      inv_mul := fun a b c => by
        ext i j
        rw [Matrix.mul_apply, Matrix.one_apply]
        exact sub_eq_zero.mp (h (.inr (.inr (.inl ⟨a,b,c,i,j⟩))))
      hexagon_forward := fun a b c d e g i j n o =>
        sub_eq_zero.mp (h (.inr (.inr (.inr (.inl ⟨a,b,c,d,e,g,i,j,n,o⟩)))))
      hexagon_reverse := fun a b c d f g u w n o =>
        sub_eq_zero.mp (h (.inr (.inr (.inr (.inr ⟨a,b,c,d,f,g,u,w,n,o⟩))))) }
    refine ⟨A,B,v ∘ N.extraCoord,?_⟩
    funext z
    rcases z with p | ⟨a,b,c,bits,i,j⟩ | u
    · exact congrFun (N.coordinates_recouplingOfSolution (v ∘ Sum.inl) ha) p
    · cases bits <;> rfl
    · rfl
  · rintro ⟨A,B,x,rfl⟩
    exact N.symbolResidual_symbolPoint A B x

end CatLib.FusionMultiplicity.Rules
