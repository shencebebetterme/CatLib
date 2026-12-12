module

public import CatLib.TQFT.Framing
public import CatLib.Modular.HopfLink
public import CatLib.Modular.AlgebraicGaussSums

/-!
# Framed closures over the coefficient field

Close the actual powers of the twist before passing to scalars. The two
orientations used for the Hopf matrix in EGNO §8.13 and Bakalov–Kirillov
§3.1 differ by dualizing the first color.
-/

@[expose] public section
noncomputable section
namespace CatLib.RibbonStructure
open CategoryTheory MonoidalCategory FusionCenter

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "scalar" => AlgEquiv.symm (TensorCategory.unitEndEquiv (k := k) (C := C))
local notation "d" => ribbonSimpleDimensionOver k r

/-- For every simple color, `m` full twists act by `θᵢ^m` on the strand. -/
theorem framing_simple (X : C) [Simple X] (m : ℤ) :
    (r.framing m).hom.app X = twistScalar k r (SimpleClass.of X) ^ m • 𝟙 X :=
  r.framing_app_of_scalar (Vafa.twistUnit k r (SimpleClass.of X))
    (Vafa.twist_of_simple k r X).symm m

/-- On a simple representative the scalar evaluation is `θᵢ^m dᵢ`,
including inverse twists when `m < 0`. -/
theorem framedUnknot_rep (i : L) (m : ℤ) :
    scalar (r.framedUnknot i.rep m) = twistScalar k r i ^ m * d i := by
  change ribbonTrace k r i.rep ((r.framing m).hom.app i.rep) = _
  rw [framing_simple k, SimpleClass.of_rep, map_smul, smul_eq_mul]

/-- The unknot value depends on a simple color `X` only through its class `[X]`. -/
theorem framedUnknot_simple (X : C) [Simple X] (m : ℤ) :
    scalar (r.framedUnknot X m) =
      twistScalar k r (SimpleClass.of X) ^ m * d (SimpleClass.of X) := by
  rw [← r.framedUnknot_iso (SimpleClass.repOfIso X), framedUnknot_rep]

omit [IsAlgClosed k] in
/-- The positive orientation gives exactly the positive Hopf entry `S(i,j)`. -/
theorem positiveHopf_rep (i j : L) :
    scalar (r.positiveHopf i.rep j.rep) = r.sMatrix k i j := rfl

omit [IsAlgClosed k] in
/-- On arbitrary simple colors, the double crossing gives `S([X],[Y])`. -/
theorem positiveHopf_simple (X Y : C) [Simple X] [Simple Y] :
    scalar (r.positiveHopf X Y) = r.sMatrix k (SimpleClass.of X) (SimpleClass.of Y) := by
  rw [← r.positiveHopf_iso (SimpleClass.repOfIso X) (SimpleClass.repOfIso Y), positiveHopf_rep]

/-- Reversing the first orientation evaluates the crossing diagram on
`Xᵢᘁ ⊗ Xⱼ`. This is the Bakalov–Kirillov entry `hopfLinkMatrix i j`. -/
theorem positiveHopf_dual_left (i j : L) :
    scalar (r.positiveHopf (i.repᘁ : C) j.rep) = hopfLinkMatrix k r i j := by
  let e := @SimpleClass.repOfIso _ _ _ (i.repᘁ) (simple_rightDual k i.rep)
  exact congrArg scalar (r.positiveHopf_iso e.symm (Iso.refl j.rep))

variable [Fintype (SimpleClass C)]

/-- Resolve any color into simple channels, keeping the multiplicity of
`Xᵢ` in the evaluation `∑ᵢ [X : Xᵢ] θᵢ^m dᵢ` for every signed framing. -/
theorem framedUnknot_sum (X : C) (m : ℤ) :
    scalar (r.framedUnknot X m) =
      ∑ i : L, (Module.finrank k (i.rep ⟶ X) : k) * (twistScalar k r i ^ m * d i) := by
  refine (ribbonTrace_sum_simples k r (r.framing m).hom X).trans ?_
  exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (r.framedUnknot_rep k i m)

/-- Modularity lets one move the reversed orientation across the link,
`S(iᘁ,j) = S(i,jᘁ)`, as an equality of closed categorical morphisms. -/
theorem positiveHopf_move_dual (hm : r.IsModular k) (i j : L) :
    r.positiveHopf (i.repᘁ : C) j.rep = r.positiveHopf i.rep (j.repᘁ : C) := by
  apply (scalar).injective
  rw [positiveHopf_dual_left, positiveHopf_comm r i.rep, positiveHopf_dual_left]
  exact (sMatrix_move_dual_over k r hm i j).trans (r.sMatrix_comm k i (fusionDualClass k j))

end CatLib.RibbonStructure
