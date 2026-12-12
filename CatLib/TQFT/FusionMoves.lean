module

public import CatLib.TQFT.TensorChannels
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Fusion and exchange on genus-zero blocks

The source `T` stays fixed. The `F`-move glues the left tree, applies the
associator and cuts the right tree. The `R`-move postcomposes with the
braiding. Rows label the initial basis and columns the final basis, in
the convention of `CatLib.Recoupling.homMatrix`. Both vertex multiplicity
indices are retained on either side of the `F`-move.

Compare Bakalov and Kirillov, *Lectures on Tensor Categories and Modular
Functors*, §§1.1 and 5.4.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory Module
open scoped Classical TensorProduct DirectSum
namespace CatLib.ModularFunctor

section Coordinates
variable (k : Type*) [Semiring k] {U V W : Type*} [AddCommMonoid U] [Module k U]
    [AddCommMonoid V] [Module k V]
    [AddCommMonoid W] [Module k W] {ι κ ν : Type*}

/-- Row `i` of a move `e` consists of the coefficients of `e(Bᵢ)` in `B'`. -/
def moveMatrix (e : U ≃ₗ[k] V) (B : Basis ι k U) (B' : Basis κ k V) : Matrix ι κ k :=
  fun i j => B'.repr (e (B i)) j

/-- Recover `e(Bᵢ) = ∑ⱼ Mᵢⱼ B'ⱼ` from the row of coefficients. -/
theorem moveMatrix_expansion [Fintype κ] (e : U ≃ₗ[k] V) (B : Basis ι k U)
    (B' : Basis κ k V) (i : ι) :
    ∑ j, moveMatrix k e B B' i j • B' j = e (B i) :=
  B'.sum_repr _

/-- Composition in row coordinates is left-to-right multiplication. -/
theorem moveMatrix_trans [Fintype κ] (e : U ≃ₗ[k] V) (f : V ≃ₗ[k] W)
    (B : Basis ι k U) (B' : Basis κ k V) (B'' : Basis ν k W) :
    moveMatrix k (e ≪≫ₗ f) B B'' = moveMatrix k e B B' * moveMatrix k f B' B'' := by
  ext i j
  change B''.repr (f (e (B i))) j = _
  rw [← moveMatrix_expansion k e B B' i]
  simp only [map_sum, map_smul, moveMatrix, Matrix.mul_apply, Finsupp.finsetSum_apply,
    Finsupp.smul_apply, smul_eq_mul]

/-- A forward move and the reverse move cancel in all multiplicity spaces. -/
theorem moveMatrix_mul_symm [Fintype κ] [DecidableEq ι] (e : U ≃ₗ[k] V)
    (B : Basis ι k U) (B' : Basis κ k V) :
    moveMatrix k e B B' * moveMatrix k e.symm B' B = 1 := by
  rw [← moveMatrix_trans]
  ext i j
  simp [moveMatrix, Matrix.one_apply, Finsupp.single_apply]

end Coordinates

section ChannelBasis
variable (k : Type*) [CommSemiring k] {ι : Type*} {U V I J : ι → Type*}
    [∀ i, AddCommMonoid (U i)] [∀ i, Module k (U i)]
    [∀ i, AddCommMonoid (V i)] [∀ i, Module k (V i)]
    (P : ∀ i, Basis (I i) k (U i)) (Q : ∀ i, Basis (J i) k (V i))

/-- The basis of `⨁ᵢ Uᵢ ⊗ Vᵢ` indexed by triples `(i,a,b)`. -/
def channelBasis : Basis (Σ i, I i × J i) k (⨁ i, U i ⊗[k] V i) :=
  DFinsupp.basis fun i => (P i).tensorProduct (Q i)

/-- The basis vector at `(i,a,b)` is the insertion of `Pᵢ(a) ⊗ Qᵢ(b)`. -/
theorem channelBasis_apply [DecidableEq ι] (x : Σ i, I i × J i) :
    channelBasis k P Q x =
      DirectSum.lof k ι (fun i => U i ⊗[k] V i) x.1 (P x.1 x.2.1 ⊗ₜ[k] Q x.1 x.2.2) := by
  rcases x with ⟨i, a, b⟩
  simp [channelBasis, DFinsupp.basis, DirectSum.lof]
  rfl

end ChannelBasis

section Fusion
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    (X Y Z T : C)
local notation "L" => SimpleClass C

/-- The `F`-move between the two fusion trees for a four-point block. -/
def fMove :
    (⨁ i : L, (i.rep ⟶ X ⊗ Y) ⊗[k] (T ⟶ i.rep ⊗ Z)) ≃ₗ[k]
    (⨁ i : L, (i.rep ⟶ Y ⊗ Z) ⊗[k] (T ⟶ X ⊗ i.rep)) :=
  leftChannels k (X ⊗ Y) Z T ≪≫ₗ Linear.homCongr k (Iso.refl T) (α_ X Y Z) ≪≫ₗ
    (rightChannels k X (Y ⊗ Z) T).symm

/-- Gluing after `F` recovers the reassociated pure left channel `g ≫ (f ▷ Z) ≫ α`. -/
theorem fMove_leftChannel (i : L) (f : i.rep ⟶ X ⊗ Y) (g : T ⟶ i.rep ⊗ Z) :
    rightChannels k X (Y ⊗ Z) T (fMove k X Y Z T (leftChannel k (X ⊗ Y) Z T i f g)) =
      g ≫ f ▷ Z ≫ (α_ X Y Z).hom := by
  simp [fMove, Linear.homCongr_apply]

variable {I J K N : SimpleClass C → Type*}
    (P : ∀ i : SimpleClass C, Basis (I i) k (i.rep ⟶ X ⊗ Y))
    (Q : ∀ i : SimpleClass C, Basis (J i) k (T ⟶ i.rep ⊗ Z))
    (U : ∀ i : SimpleClass C, Basis (K i) k (i.rep ⟶ Y ⊗ Z))
    (V : ∀ i : SimpleClass C, Basis (N i) k (T ⟶ X ⊗ i.rep))

/-- Entries `F_(i,a,b),(j,c,d)` for arbitrary choices of all four trivalent bases. -/
def fMatrix : Matrix (Σ i, I i × J i) (Σ j, K j × N j) k :=
  moveMatrix k (fMove k X Y Z T) (channelBasis k P Q) (channelBasis k U V)

/-- A single entry of `F` is the right-channel coordinate of the reassociated left tree. -/
theorem fMatrix_apply (a : Σ i, I i × J i) (b : Σ j, K j × N j) :
    fMatrix k X Y Z T P Q U V a b =
      (channelBasis k U V).repr ((rightChannels k X (Y ⊗ Z) T).symm
        (Q a.1 a.2.2 ≫ P a.1 a.2.1 ▷ Z ≫ (α_ X Y Z).hom)) b := by
  rw [fMatrix, moveMatrix, channelBasis_apply k P Q]
  rw [← fMove_leftChannel k X Y Z T a.1 (P a.1 a.2.1) (Q a.1 a.2.2),
    LinearEquiv.symm_apply_apply]
  rfl

/-- The `F`-move on a pure basis vector, expanded in the right channel direct sum. -/
theorem fMove_expansion [Fintype (SimpleClass C)] [∀ i, Fintype (K i)] [∀ i, Fintype (N i)]
    (a : Σ i, I i × J i) :
    ∑ b, fMatrix k X Y Z T P Q U V a b •
        rightChannel k X (Y ⊗ Z) T b.1 (U b.1 b.2.1) (V b.1 b.2.2) =
      fMove k X Y Z T (leftChannel k (X ⊗ Y) Z T a.1 (P a.1 a.2.1) (Q a.1 a.2.2)) := by
  simpa only [fMatrix, leftChannel, rightChannel, channelBasis_apply] using
    moveMatrix_expansion k (fMove k X Y Z T) (channelBasis k P Q) (channelBasis k U V) a

/-- The full `F`-symbol expansion of the reassociated morphism in the right channels. -/
theorem fMatrix_expansion [Fintype (SimpleClass C)] [∀ i, Fintype (K i)] [∀ i, Fintype (N i)]
    (a : Σ i, I i × J i) :
    ∑ b, fMatrix k X Y Z T P Q U V a b • (V b.1 b.2.2 ≫ X ◁ U b.1 b.2.1) =
      Q a.1 a.2.2 ≫ P a.1 a.2.1 ▷ Z ≫ (α_ X Y Z).hom := by
  simpa only [map_sum, map_smul, rightChannels_rightChannel, fMove_leftChannel] using
    congrArg (rightChannels k X (Y ⊗ Z) T) (fMove_expansion k X Y Z T P Q U V a)

end Fusion

section Exchange
variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] (X Y T : C)

/-- Positive exchange `R : Hom(T,X ⊗ Y) ≃ₗ[k] Hom(T,Y ⊗ X)`. -/
def rMove : (T ⟶ X ⊗ Y) ≃ₗ[k] (T ⟶ Y ⊗ X) :=
  Linear.homCongr k (Iso.refl T) (β_ X Y)

/-- A positive exchange sends `f` to `f ≫ β(X,Y)`. -/
@[simp] theorem rMove_apply (f : T ⟶ X ⊗ Y) :
    rMove k X Y T f = f ≫ (β_ X Y).hom := by
  simp [rMove, Linear.homCongr_apply]

/-- Two exchanges are the monodromy, even when the channel is not simple. -/
theorem rMove_monodromy (f : T ⟶ X ⊗ Y) :
    rMove k Y X T (rMove k X Y T f) = f ≫ (doubleBraiding X Y).hom := by
  simp [doubleBraiding]

variable {ι κ : Type*} (B : Basis ι k (T ⟶ X ⊗ Y)) (B' : Basis κ k (T ⟶ Y ⊗ X))

/-- Entries `Rᵢⱼ` for arbitrary incoming fusion multiplicities. -/
def rMatrix : Matrix ι κ k := moveMatrix k (rMove k X Y T) B B'

/-- The entry `Rᵢⱼ` is the `j`-coordinate of `Bᵢ ≫ β(X,Y)`. -/
theorem rMatrix_apply (i : ι) (j : κ) :
    rMatrix k X Y T B B' i j = B'.repr (B i ≫ (β_ X Y).hom) j := by
  rw [rMatrix, moveMatrix, rMove_apply]

/-- The `R`-symbol expansion `∑ⱼ Rᵢⱼ B'ⱼ = Bᵢ ≫ β(X,Y)`. -/
theorem rMatrix_expansion [Fintype κ] (i : ι) :
    ∑ j, rMatrix k X Y T B B' i j • B' j = B i ≫ (β_ X Y).hom :=
  (moveMatrix_expansion k (rMove k X Y T) B B' i).trans (rMove_apply k X Y T _)

/-- The product of the two exchange matrices has entries of the double braiding. -/
theorem rMatrix_monodromy [Fintype κ] (i j : ι) :
    (rMatrix k X Y T B B' * rMatrix k Y X T B' B) i j =
      B.repr (B i ≫ (doubleBraiding X Y).hom) j := by
  rw [rMatrix, rMatrix, ← moveMatrix_trans]
  exact congrArg (fun v => B.repr v j) (rMove_monodromy k X Y T (B i))

end Exchange

/-- Balancing on simple labels gives `R(X,Y) R(Y,X) = θ_T / (θ_X θ_Y) • I`,
including every copy of the simple source `T`. -/
theorem rMatrix_balancing (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C) (X Y T : C) [Simple X] [Simple Y] [Simple T]
    {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (B : Basis ι k (T ⟶ X ⊗ Y)) (B' : Basis κ k (T ⟶ Y ⊗ X)) :
    rMatrix k X Y T B B' * rMatrix k Y X T B' B =
      ((Vafa.twistUnit k r (SimpleClass.of T) /
        (Vafa.twistUnit k r (SimpleClass.of X) * Vafa.twistUnit k r (SimpleClass.of Y)) : kˣ) : k) •
        (1 : Matrix ι ι k) := by
  ext i j
  rw [rMatrix_monodromy, Vafa.doubleBraiding_channel k r]
  simp [Matrix.one_apply, Finsupp.single_apply]

end CatLib.ModularFunctor
