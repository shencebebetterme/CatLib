import CatLib.TQFT.GradedBlocks

/-! Order-sensitive charge conservation, valid also for nonabelian grading groups. -/
open CatLib CatLib.ModularFunctor CatLib.TwistedGradedVec
open CategoryTheory
open scoped Classical
noncomputable section
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω h
local instance : Fintype (SimpleClass V) :=
  Fintype.ofEquiv G (GradedVec.simpleClassEquiv k)

example : block k V 2 [] ≃ₗ[k] ((Fin 2 → G) → k) :=
  gradedClosed h 2

example (g : ℕ) (a b : G) :
    Module.finrank k (block k V g
      [boundaryLine h a, boundaryLine h b, boundaryLine h (a * b)⁻¹]) =
        Fintype.card G ^ g := by
  refine (graded_selection h g [a, b, (a * b)⁻¹]).trans ?_
  simp [← mul_assoc]

example (g : ℕ) (a b : G) (hab : a * b ≠ b * a) :
    Module.finrank k (block k V g
      [boundaryLine h b, boundaryLine h a, boundaryLine h (a * b)⁻¹]) = 0 := by
  refine (graded_selection h g [b, a, (a * b)⁻¹]).trans ?_
  simp only [List.prod_cons, List.prod_nil, mul_one, ← mul_assoc, mul_inv_eq_one,
    Ne.symm hab, ite_false]

#print axioms pointedStep
#print axioms pointedCoordinates
#print axioms pointed_closed_finrank
#print axioms pointed_selection
#print axioms wordLineIso
#print axioms gradedClosed
#print axioms GradedVec.lineHom_finrank
#print axioms gradedCoordinates
#print axioms graded_selection
