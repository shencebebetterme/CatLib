module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Topology.Covering.FundamentalGroupCircle
public import Mathlib.Topology.Homotopy.Product

/-!
# Fundamental groups of products and the circle direction

For calculating finite gauge theory on `X × S¹`, a loop gives a based loop in `X`
and the winding number of its projection to `S¹`. Both operations are defined on
homotopy classes and preserve multiplication. Compare A. Hatcher, *Algebraic
Topology*, §1.1 on product spaces and homotopy invariance of `π₁`.
-/

@[expose] public section
noncomputable section
open scoped ContinuousMap
namespace CatLib.TQFT

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A homotopy equivalence `e` induces `π₁(X,x) ≃* π₁(Y,e x)` by mapping loops.
The equivalence of fundamental groupoids handles changes of basepoint. -/
def fundamentalHomotopyEquiv (e : X ≃ₕ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv e).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk x)

/-- The fundamental group is invariant under homeomorphism, with the basepoint
transported by the given map. -/
def fundamentalHomeomorph (e : X ≃ₜ Y) (x : X) :
    FundamentalGroup X x ≃* FundamentalGroup Y (e x) :=
  fundamentalHomotopyEquiv e.toHomotopyEquiv x

@[simp] theorem fundamentalHomeomorph_apply (e : X ≃ₜ Y) (x : X) (q : FundamentalGroup X x) :
    fundamentalHomeomorph e x q = FundamentalGroup.map (e : C(X, Y)) x q := rfl

/-- The product theorem `π₁(X × Y,(x,y)) ≃* π₁(X,x) × π₁(Y,y)`.
The inverse takes pointwise products of loops, with no connectedness assumptions. -/
def fundamentalProd (x : X) (y : Y) :
    FundamentalGroup (X × Y) (x, y) ≃* FundamentalGroup X x × FundamentalGroup Y y where
  toFun q := (FundamentalGroup.map .fst (x, y) q, FundamentalGroup.map .snd (x, y) q)
  invFun q := FundamentalGroup.fromPath
    (Path.Homotopic.prod (FundamentalGroup.toPath q.1) (FundamentalGroup.toPath q.2))
  left_inv q := congrArg FundamentalGroup.fromPath
    (Path.Homotopic.prod_projLeft_projRight (FundamentalGroup.toPath q))
  right_inv q := Prod.ext
    (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.projLeft_prod (FundamentalGroup.toPath q.1) (FundamentalGroup.toPath q.2)))
    (congrArg FundamentalGroup.fromPath
      (Path.Homotopic.projRight_prod (FundamentalGroup.toPath q.1) (FundamentalGroup.toPath q.2)))
  map_mul' q r := Prod.ext (map_mul (FundamentalGroup.map .fst (x, y)) q r)
    (map_mul (FundamentalGroup.map .snd (x, y)) q r)

@[simp] theorem fundamentalProd_apply (x : X) (y : Y) (q : FundamentalGroup (X × Y) (x, y)) :
    fundamentalProd x y q =
      (FundamentalGroup.map .fst (x, y) q, FundamentalGroup.map .snd (x, y) q) := rfl

variable {p : ℝ} [Fact (0 < p)]

/-- The circle direction contributes a copy of `ℤ` by winding number.
This identifies `π₁(X × S¹)` with the group used in the finite gauge trace. -/
def fundamentalCircleProd (x : X) (y : AddCircle p) :
    FundamentalGroup (X × AddCircle p) (x, y) ≃* FundamentalGroup X x × Multiplicative ℤ :=
  (fundamentalProd x y).trans
    (MulEquiv.prodCongr (MulEquiv.refl _) (AddCircle.windingNumberIso y))

/-- The integer coordinate of the product is the winding number in the circle. -/
@[simp] theorem fundamentalCircleProd_windingNumber (x : X) (y : AddCircle p)
    (q : FundamentalGroup (X × AddCircle p) (x, y)) :
    (fundamentalCircleProd x y q).2.toAdd =
      AddCircle.windingNumber (FundamentalGroup.map .snd (x, y) q) := rfl

section Indexed

variable {ι : Type*} {Z : ι → Type*} [∀ i, TopologicalSpace (Z i)]

/-- Projection to each factor identifies `π₁(∏ᵢ Zᵢ)` with `∏ᵢ π₁(Zᵢ)`.
This also applies to products with infinitely many factors. -/
def fundamentalPi (z : ∀ i, Z i) :
    FundamentalGroup (∀ i, Z i) z ≃* ∀ i, FundamentalGroup (Z i) (z i) where
  toFun q i := FundamentalGroup.map ⟨_, continuous_apply i⟩ z q
  invFun q := FundamentalGroup.fromPath
    (Path.Homotopic.pi (as := z) (bs := z) (fun i => FundamentalGroup.toPath (q i)))
  left_inv q := congrArg FundamentalGroup.fromPath
    (Path.Homotopic.pi_proj (FundamentalGroup.toPath q))
  right_inv q := funext fun i => congrArg FundamentalGroup.fromPath
    (Path.Homotopic.proj_pi (as := z) (bs := z) i (fun j => FundamentalGroup.toPath (q j)))
  map_mul' q r := funext fun i =>
    map_mul (FundamentalGroup.map ⟨_, continuous_apply i⟩ z) q r

/-- For a torus, the complete list of coordinate winding numbers gives
`π₁((S¹)ⁿ) ≃* ℤⁿ` when `ι = Fin n`. -/
def fundamentalTorus (z : ι → AddCircle p) :
    FundamentalGroup (ι → AddCircle p) z ≃* (ι → Multiplicative ℤ) :=
  (fundamentalPi z).trans (MulEquiv.piCongrRight fun i => AddCircle.windingNumberIso (z i))

end Indexed
end CatLib.TQFT
