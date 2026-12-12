module

public import CatLib.TQFT.FramingScalar
public import CatLib.FusionCategory.IsotypicBasis

/-!
# Fusion of parallel ribbons inside a trace

An additive functor `F` describes the rest of the open diagram around
a varying strand. Cutting this strand through the `i`-isotypic projector
resolves the closure into a sum over a basis of `Hom(Xᵢ,X)`. When the
coupon is natural, every basis vector contributes the same closure.
For `X = U ⊗ V` this gives the parallel ribbon rule with multiplicity
`Nᵢ = dim Hom(Xᵢ,U ⊗ V)`. The equalities hold in `End(𝟙)`.

See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§2.3, and EGNO, *Tensor Categories*, §8.20.
-/

@[expose] public section
noncomputable section

namespace CatLib.RibbonStructure
open CategoryTheory MonoidalCategory Semisimple FusionCenter
open scoped Classical

section Closure

variable {D : Type*} [Category* D] [MonoidalCategory D] [BraidedCategory D] [RigidCategory D]
    [Preadditive D] [MonoidalPreadditive D] (r : RibbonStructure D)

/-- Additivity `tr(∑ fᵢ) = ∑ tr(fᵢ)` of closure before choosing scalar coordinates. -/
theorem trace_sum {X : D} {I : Type*} (s : Finset I) (f : I → (X ⟶ X)) :
    r.trace (∑ i ∈ s, f i) = ∑ i ∈ s, r.trace (f i) := by
  apply End.ext
  rw [End.sum_asHom]
  simp only [trace_eq_closure, Preadditive.sum_comp, sum_whiskerRight,
    Preadditive.comp_sum]

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] {F : C ⥤ D} [F.Additive] (X : C)

/-- Cut the strand through a single isotypic projector `Pᵢ`. Each basis vector `bⱼ`
of `Hom(Xᵢ,X)` contributes the closure of `F(bⱼ) ≫ z ≫ F(πⱼ)`. -/
theorem trace_map_isotypic (z : F.obj X ⟶ F.obj X) (i : SimpleClass C)
    {I : Type*} [Fintype I] (b : Module.Basis I k (i.rep ⟶ X)) :
    r.trace (F.map ((simpleSupportProjector k (· = i)).app X) ≫ z) =
      ∑ j, r.trace (F.map (b j) ≫ z ≫ F.map (projectionOfBasis k i b j)) := by
  rw [← sum_projectionOfBasis k i X b, F.map_sum, Preadditive.sum_comp, trace_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [F.map_comp, Category.assoc, trace_cyclic, Category.assoc]

/-- A natural coupon `a : F ⟶ F` restricts to the same endomorphism
`a.app Xᵢ` on each copy of the simple, even if this multiplicity exceeds one. -/
theorem trace_natural_isotypic (a : F ⟶ F) (i : SimpleClass C) :
    r.trace (F.map ((simpleSupportProjector k (· = i)).app X) ≫ a.app X) =
      Module.finrank k (i.rep ⟶ X) • r.trace (a.app i.rep) := by
  let b := Module.finBasis k (i.rep ⟶ X)
  rw [trace_map_isotypic r k X _ i b]
  have channel (j) : F.map (b j) ≫ a.app X ≫ F.map (projectionOfBasis k i b j) =
      a.app i.rep := by
    rw [← Category.assoc, a.naturality, Category.assoc, ← F.map_comp, comp_projectionOfBasis]
    simp
  simp only [channel, Finset.sum_const, Finset.card_univ, Fintype.card_fin]

variable [Fintype (SimpleClass C)]

/-- An arbitrary coupon `z` can be cut along all isotypic projectors,
giving the sum of `tr(F(Pᵢ) ≫ z)` with no naturality required. -/
theorem trace_sum_isotypic (z : F.obj X ⟶ F.obj X) :
    r.trace z =
      ∑ i : SimpleClass C, r.trace (F.map ((simpleSupportProjector k (· = i)).app X) ≫ z) := by
  have total : ∑ i : SimpleClass C, (simpleSupportProjector k (· = i)).app X = 𝟙 X := by
    apply hom_ext_from_simple k
    intro j f
    rw [Preadditive.comp_sum]
    simp [comp_simpleSupportProjector]
  rw [← trace_sum, ← Preadditive.sum_comp, ← F.map_sum, total]
  change _ = r.trace (F.map (𝟙 X) ≫ z)
  rw [F.map_id, Category.id_comp]

/-- Resolve any coupon using a basis on every fusion channel. The
index `j` runs over every copy of the simple `Xᵢ` inside `X`. -/
theorem trace_channels (z : F.obj X ⟶ F.obj X) {J : SimpleClass C → Type*}
    [∀ i, Fintype (J i)] (b : ∀ i : SimpleClass C, Module.Basis (J i) k (i.rep ⟶ X)) :
    r.trace z = ∑ i : SimpleClass C, ∑ j,
      r.trace (F.map (b i j) ≫ z ≫ F.map (projectionOfBasis k i (b i) j)) := by
  refine (r.trace_sum_isotypic k X (F := F) z).trans ?_
  exact Finset.sum_congr rfl fun i _ => r.trace_map_isotypic k X z i (b i)

/-- The trace of a natural endomorphism of any additive functor `F` splits
as `∑ᵢ [X : Xᵢ] • tr(aᵢ)`. The target need only be preadditive ribbon. -/
theorem trace_natural_sum (a : F ⟶ F) :
    r.trace (a.app X) =
      ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) • r.trace (a.app i.rep) := by
  refine (r.trace_sum_isotypic k X (F := F) (a.app X)).trans ?_
  exact Finset.sum_congr rfl fun i _ => r.trace_natural_isotypic k X a i

/-- Fuse parallel ribbons `X,Y` in any additive, natural context. -/
theorem trace_parallel (Y : C) (a : F ⟶ F) :
    r.trace (a.app (X ⊗ Y)) =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep • r.trace (a.app i.rep) :=
  r.trace_natural_sum k (X ⊗ Y) a

end Closure

section Hopf

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    [RigidCategory C] (r : RibbonStructure C)

/-- An `m`-framed cable followed by a positive meridian of color `Z`,
natural in the cable color. -/
def framedMeridian (Z : C) (m : ℤ) : tensorRight Z ⟶ tensorRight Z where
  app X := (r.framing m).hom.app X ▷ Z ≫ (β_ X Z).hom ≫ (β_ Z X).hom
  naturality {X Y} f := by
    change f ▷ Z ≫ _ = _ ≫ f ▷ Z
    rw [← Category.assoc, ← comp_whiskerRight, framing_naturality, comp_whiskerRight]
    simp only [Category.assoc, Functor.id_obj, BraidedCategory.braiding_naturality_left_assoc,
      BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality_right_assoc]

end Hopf

section Examples

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "scalar" => AlgEquiv.symm (TensorCategory.unitEndEquiv (k := k) (C := C))

/-- Closing the parallel cable with common framing `m` gives a sum of framed unknots. -/
theorem framedUnknot_parallel (X Y : C) (m : ℤ) :
    r.framedUnknot (X ⊗ Y) m =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep • r.framedUnknot i.rep m :=
  r.trace_parallel k X Y (r.framing m).hom

/-- A positive Hopf link whose first component is the cable `X ⊗ Y`
resolves into simple Hopf links with unchanged second component `Z`. -/
theorem positiveHopf_parallel (X Y Z : C) :
    r.positiveHopf (X ⊗ Y) Z =
      ∑ i : SimpleClass C, fusionMultiplicity k X Y i.rep • r.positiveHopf i.rep Z := by
  simpa [framedMeridian, positiveHopf] using r.trace_parallel k X Y (r.framedMeridian Z 0)

omit [Fintype (SimpleClass C)] in
/-- The trace of the framed meridian on two simple colors is `θᵢ^m Sᵢⱼ`. -/
theorem framedMeridian_simple (i j : SimpleClass C) (m : ℤ) :
    scalar (r.trace ((r.framedMeridian j.rep m).app i.rep)) =
      twistScalar k r i ^ m * r.sMatrix k i j := by
  change ribbonTrace k r (i.rep ⊗ j.rep)
    ((r.framing m).hom.app i.rep ▷ j.rep ≫ (β_ _ _).hom ≫ (β_ _ _).hom) = _
  simp only [Functor.id_obj]
  rw [framing_simple k, SimpleClass.of_rep, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp, map_smul, smul_eq_mul]
  rfl

/-- A linked component with common framing `m` contributes
`∑ᵢ Nᵢ θᵢ^m Sᵢⱼ`, including negative framings. -/
theorem framedMeridian_parallel (X Y : C) (j : SimpleClass C) (m : ℤ) :
    scalar (r.trace ((r.framedMeridian j.rep m).app (X ⊗ Y))) =
      ∑ i : SimpleClass C, (fusionMultiplicity k X Y i.rep : k) *
        (twistScalar k r i ^ m * r.sMatrix k i j) := by
  rw [trace_parallel r k X Y (r.framedMeridian j.rep m), map_sum]
  simp only [nsmul_eq_mul, map_mul, map_natCast, framedMeridian_simple]

end Examples

end CatLib.RibbonStructure
