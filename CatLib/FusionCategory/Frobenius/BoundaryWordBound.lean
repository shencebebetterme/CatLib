/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:11:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PrimitiveCommutant

/-! # A ten-copy bound for the five sides -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hodge.Weighted
open groupCohomology Boundary Sphere Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {r : ℕ} {V W : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

open External

variable {ρ : Representation ℂ (Ordered r 5) V}

def reverseSide (e : Side) : Side :=
  ⟨(e.val.1,e.val.2.2,e.val.2.1),e.property.seam,e.property.finish,e.property.start,
    Or.symm e.property.alternate,e.property.right,e.property.left⟩

def oriented (j : Ends) : Side :=
  if j.2 then reverseSide j.1 else j.1

theorem face_eq (r : ℕ) (j : Ends) : face r j = side r (oriented j) := by
  rcases j with ⟨e,(_|_)⟩
  · rfl
  change (side r e).comp (Four.turnPair r) = side r (reverseSide e)
  apply Four.hom_ext
  · rw [MonoidHom.comp_apply,(Four.turnPair_endpoints r).1,
      (endpoints r e).2,(endpoints r _).1]
    rfl
  rw [MonoidHom.comp_apply,(Four.turnPair_endpoints r).2,
    (endpoints r e).1,(endpoints r _).2]
  rfl

open Polygon

def fiveSides : Fin 5 → Side :=
  ![⟨(S₀,P,Q),side0⟩,⟨(T,R,Q),side1⟩,⟨(P,R,S₀),side2⟩,
    ⟨(Q,T,S₀),side3⟩,⟨(R,T,P),side4⟩]

def directed (j : Fin 5 × Bool) : Side := oriented (fiveSides j.1,j.2)

private theorem list_diagonals {s : Diagonal} (e : diagonal s) :
    s = S₀ ∨ s = T ∨ s = P ∨ s = Q ∨ s = R := by
  unfold diagonal at e
  simp only [S₀,T,P,Q,R,Prod.ext_iff,Fin.ext_iff]
  omega

theorem directed_onto : Function.Surjective directed := by
  rintro ⟨⟨s,x,y⟩,e⟩
  change Edge s x y at e
  have h : x ≠ s := fun h => e.right (h ▸ e.alternate)
  have k : y ≠ s := fun h => e.left (h ▸ (show crosses y x from Or.symm e.alternate))
  obtain ⟨d,a,b,f,i,j⟩ := e
  rcases list_diagonals d with rfl|rfl|rfl|rfl|rfl <;>
    rcases list_diagonals a with rfl|rfl|rfl|rfl|rfl <;>
    (try first | exact (h rfl).elim
               | exact (i (by unfold crosses; decide)).elim)
  all_goals
    rcases list_diagonals b with rfl|rfl|rfl|rfl|rfl <;>
      (try first | exact (k rfl).elim
                 | exact (j (by unfold crosses; decide)).elim
                 | exact False.elim ((by unfold crosses; decide : ¬ crosses _ _) f))
  all_goals
    first
    | exact ⟨(0,false),Subtype.ext rfl⟩
    | exact ⟨(0,true),Subtype.ext rfl⟩
    | exact ⟨(1,false),Subtype.ext rfl⟩
    | exact ⟨(1,true),Subtype.ext rfl⟩
    | exact ⟨(2,false),Subtype.ext rfl⟩
    | exact ⟨(2,true),Subtype.ext rfl⟩
    | exact ⟨(3,false),Subtype.ext rfl⟩
    | exact ⟨(3,true),Subtype.ext rfl⟩
    | exact ⟨(4,false),Subtype.ext rfl⟩
    | exact ⟨(4,true),Subtype.ext rfl⟩

theorem card_side_le : Fintype.card Side ≤ 10 := by
  simpa using Fintype.card_le_of_surjective directed directed_onto

theorem boundary_bound (b : cocycles₁ (Rep.of ρ)) :
    finrank ℂ (support (boundary b)).toSubmodule ≤ 10 * finrank ℂ V := by
  let L : (Side → V) →ₗ[ℂ] (Ends → V) := LinearMap.pi fun i => LinearMap.proj (oriented i)
  have h : (support (boundary b)).toSubmodule ≤ L.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    refine ⟨fun e => b (side r e g),?_⟩
    funext j
    change b (side r (oriented j) g) = b (face r j g)
    rw [face_eq]
  refine (Submodule.finrank_mono h).trans (L.finrank_range_le.trans ?_)
  rw [finrank_pi_fintype]
  simpa using Nat.mul_le_mul_right (finrank ℂ V) card_side_le

end CatLib.Frobenius.Hodge.Weighted
