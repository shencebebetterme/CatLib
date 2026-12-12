import CatLib.TQFT.FusionMoves

/-! # Multiplicity coordinates, inverse reassociation and trivial monodromy -/

noncomputable section
open CategoryTheory MonoidalCategory Module CatLib CatLib.ModularFunctor
open scoped Classical TensorProduct

variable (k : Type*) [Field k]

/-- Both multiplicity indices remain visible even for a single channel. -/
example (x : Fin 2) (y : Fin 3) :
    channelBasis k (fun _ : Unit => Pi.basisFun k (Fin 2))
      (fun _ => Pi.basisFun k (Fin 3)) ⟨(), x, y⟩ =
    DirectSum.lof k Unit (fun _ => (Fin 2 → k) ⊗[k] (Fin 3 → k)) ()
      (Pi.single x 1 ⊗ₜ[k] Pi.single y 1) := by
  rw [channelBasis_apply]
  simp

variable {C : Type*} [Category* C] [FusionCategory k C] (X Y Z T : C)

section Fusion
variable [IsAlgClosed k] [Fintype (SimpleClass C)]
    {I J K N : SimpleClass C → Type*} [∀ i, Fintype (K i)] [∀ i, Fintype (N i)]
    (P : ∀ i : SimpleClass C, Basis (I i) k (i.rep ⟶ X ⊗ Y))
    (Q : ∀ i : SimpleClass C, Basis (J i) k (T ⟶ i.rep ⊗ Z))
    (U : ∀ i : SimpleClass C, Basis (K i) k (i.rep ⟶ Y ⊗ Z))
    (V : ∀ i : SimpleClass C, Basis (N i) k (T ⟶ X ⊗ i.rep))

example : fMatrix k X Y Z T P Q U V *
    moveMatrix k (fMove k X Y Z T).symm (channelBasis k U V) (channelBasis k P Q) = 1 :=
  moveMatrix_mul_symm k (fMove k X Y Z T) _ _

example (a : Σ i, I i × J i) :
    (∑ b, fMatrix k X Y Z T P Q U V a b • (V b.1 b.2.2 ≫ X ◁ U b.1 b.2.1)) ≫
      (α_ X Y Z).inv = Q a.1 a.2.2 ≫ P a.1 a.2.1 ▷ Z := by
  rw [fMatrix_expansion]
  simp

end Fusion

example [BraidedCategory C] (h : Centralizes X Y) {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Basis ι k (T ⟶ X ⊗ Y)) (B' : Basis κ k (T ⟶ Y ⊗ X)) :
    rMatrix k X Y T B B' * rMatrix k Y X T B' B = 1 := by
  ext i j
  rw [rMatrix_monodromy, show (doubleBraiding X Y).hom = 𝟙 _ from h, Category.comp_id]
  simp [Matrix.one_apply, Finsupp.single_apply]

#print axioms moveMatrix_expansion
#print axioms moveMatrix_trans
#print axioms moveMatrix_mul_symm
#print axioms channelBasis_apply
#print axioms fMove_leftChannel
#print axioms fMatrix_apply
#print axioms fMove_expansion
#print axioms fMatrix_expansion
#print axioms rMove_apply
#print axioms rMove_monodromy
#print axioms rMatrix_apply
#print axioms rMatrix_expansion
#print axioms rMatrix_monodromy
#print axioms rMatrix_balancing
