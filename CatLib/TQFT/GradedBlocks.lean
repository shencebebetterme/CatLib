module

public import CatLib.TQFT.PointedBlocks
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.Models.GradedVec.LineDimension

/-!
# Ordered blocks of cocycle-twisted graded vector spaces

These are the algebraic handle blocks of `Vec_G^ω`. For noncommutative
`G` the boundary order matters. No braiding or topological modular functor
is assumed. This is a calculation in the input category, distinct from the
finite gauge state space associated with its Drinfeld center.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical
namespace CatLib.TwistedGradedVec
open ModularFunctor
universe u
variable {k G : Type u} [Field k] [Group G] {ω : G → G → G → kˣ}
    (h : IsAssociatorCocycle ω)
local notation "V" => TwistedGradedVec ω h

/-- The line of degree `a`, viewed in the cocycle-twisted category. -/
abbrev boundaryLine (a : G) : V := GradedVec.line k a

/-- The ordered product of homogeneous lines has degree `g₁ ⋯ gₙ`.
The recursion uses the bracketing of `surfaceBlock`. -/
def wordLineIso (A : List G) :
    word (A.map (boundaryLine h)) ≅ boundaryLine h A.prod :=
  match A with
  | [] => (lineUnitIso ω h).symm
  | a :: A => whiskerLeftIso (C := V) (boundaryLine h a) (wordLineIso A) ≪≫
      GradedVec.lineTensorIso k a A.prod

variable [Fintype G] [Fintype (SimpleClass (TwistedGradedVec ω h))]

/-- The algebraic closed block is the space of functions `G^g → k`. -/
def gradedClosed (g : ℕ) : block k V g [] ≃ₗ[k] ((Fin g → G) → k) :=
  pointedClosed k (pointed ω h) g ≪≫ₗ LinearEquiv.funCongrLeft k _
    (Equiv.piCongrRight (fun _ : Fin g => (GradedVec.simpleClassEquiv k (G := G))))

/-- With prescribed boundary degrees, each tuple of handle colors carries
a map of graded lines `k₁ → k_(g₁ ⋯ gₙ)`. -/
def gradedCoordinates (g : ℕ) (A : List G) :
    block k V g (A.map (boundaryLine h)) ≃ₗ[k]
      ((Fin g → G) → (boundaryLine h 1 ⟶ boundaryLine h A.prod)) :=
  let e : G ≃ SimpleClass V := GradedVec.simpleClassEquiv k
  pointedCoordinates k (pointed ω h) (A.map (boundaryLine h)) g ≪≫ₗ
    LinearEquiv.funCongrLeft k _ (Equiv.piCongrRight
      (fun _ : Fin g => e)) ≪≫ₗ
    LinearEquiv.piCongrRight fun _ : Fin g → G =>
      Linear.homCongr k (C := V) (lineUnitIso ω h).symm (wordLineIso h A)

/-- For `Vec_G^ω`, the ordered block on homogeneous lines has dimension
`|G|^g` for total degree one and vanishes otherwise. -/
theorem graded_selection (g : ℕ) (A : List G) :
    Module.finrank k (block k V g (A.map (boundaryLine h))) =
      if A.prod = 1 then Fintype.card G ^ g else 0 := by
  refine (gradedCoordinates h g A).finrank_eq.trans ?_
  have hline : Module.finrank k (boundaryLine h 1 ⟶ boundaryLine h A.prod) =
      if A.prod = 1 then 1 else 0 := GradedVec.lineHom_finrank k _ _
  rw [Module.finrank_pi_fintype]
  simp only [hline, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]

end CatLib.TwistedGradedVec
