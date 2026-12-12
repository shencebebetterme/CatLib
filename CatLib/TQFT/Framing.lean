module

public import CatLib.TensorCategory.Ribbon.MonodromyTrace

/-!
# Integer framings and elementary ribbon closures

The sign convention is that one positive full twist acts by `θ`. Closing a
strand gives a morphism of the tensor unit, before any scalar identification.
The positive Hopf link is the trace of two positive crossings.

See Reshetikhin and Turaev, *Ribbon graphs and their invariants derived from
quantum groups* and EGNO, *Tensor Categories*, §§8.10 and 8.13.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
namespace CatLib.RibbonStructure

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [RigidCategory C]
    (r : RibbonStructure C) {X Y : C}

/-- Add `m : ℤ` full twists to a strand, using `θ⁻¹` for a negative turn.
The resulting natural isomorphism acts on every color at once. -/
def framing (m : ℤ) : 𝟭 C ≅ 𝟭 C := (Aut.of r.θ ^ m).asIso

@[simp] theorem framing_zero : r.framing 0 = Iso.refl _ := by
  rw [framing, zpow_zero]
  rfl

@[simp] theorem framing_one : r.framing 1 = r.θ := by
  rw [framing, zpow_one]

/-- Stacking framed strands adds the integers, `θ^(m+n) = θ^m ≪≫ θ^n`. -/
theorem framing_add (m n : ℤ) : r.framing (m + n) = r.framing m ≪≫ r.framing n := by
  rw [framing, add_comm, zpow_add]
  rfl

@[simp] theorem framing_neg (m : ℤ) : r.framing (-m) = (r.framing m).symm := by
  rw [framing, zpow_neg]
  rfl

/-- At a coupon `f : X ⟶ Y`, a whole number of turns slides from `Y` to `X`. -/
@[reassoc] theorem framing_naturality (m : ℤ) (f : X ⟶ Y) :
    f ≫ (r.framing m).hom.app Y = (r.framing m).hom.app X ≫ f :=
  (r.framing m).hom.naturality f

/-- Composing `m` turns with `n` turns gives the strand with framing `m+n`. -/
theorem framing_add_app (m n : ℤ) (X : C) :
    (r.framing (m + n)).hom.app X = (r.framing m).hom.app X ≫ (r.framing n).hom.app X := by
  rw [framing_add]
  rfl

/-- The mate of a full twist on `X` is the same signed twist on `Xᘁ`. -/
@[simp] theorem framing_mate (m : ℤ) (X : C) :
    rightAdjointMate ((r.framing m).hom.app X) = (r.framing m).hom.app (Xᘁ : C) := by
  have pos (n : ℕ) :
      rightAdjointMate ((r.framing n).hom.app X) = (r.framing n).hom.app (Xᘁ : C) := by
    induction n with
    | zero => simp [rightAdjointMate_id]
    | succ n ih =>
      rw [Nat.cast_succ, framing_add_app, comp_rightAdjointMate, ih, add_comm (n : ℤ),
        framing_add_app, framing_one, r.ribbon]
  cases m with
  | ofNat n => exact pos n
  | negSucc n =>
    change rightAdjointMate ((r.framing (-((n+1 : ℕ) : ℤ))).hom.app X) = _
    rw [framing_neg]
    let e := r.framing (n+1 : ℕ)
    change rightAdjointMate (e.inv.app X) = e.inv.app (Xᘁ : C)
    apply (cancel_mono (e.hom.app (Xᘁ : C))).mp
    rw [Iso.inv_hom_id_app, show e.hom.app (Xᘁ : C) = rightAdjointMate (e.hom.app X)
      from (pos _).symm, ← comp_rightAdjointMate, Iso.hom_inv_id_app, rightAdjointMate_id]
    rfl

/-- The component on `X` is the integer power in the automorphism group `Aut X`. -/
theorem framing_app (X : C) (m : ℤ) :
    (r.framing m).app X = (Aut.of (r.θ.app X) ^ m).asIso := by
  exact congrArg Aut.asIso (map_zpow (((evaluation C C).obj X).mapAut (𝟭 C)) (Aut.of r.θ) m)

/-- If the twist on `X` is multiplication by a unit `t`, then every signed
framing acts by `t^m`, even on a nonsimple color. -/
theorem framing_app_of_scalar {k : Type*} [Field k] [Preadditive C] [Linear k C]
    (t : kˣ) (h : r.θ.hom.app X = (t : k) • 𝟙 X) (m : ℤ) :
    (r.framing m).hom.app X = (t : k) ^ m • 𝟙 X := by
  let F : kˣ →* Aut X := (Aut.unitsEndEquivAut X).toMonoidHom.comp
    (Units.map (algebraMap k (End X)).toMonoidHom)
  have val (a : kˣ) : (F a).asIso.hom = (a : k) • 𝟙 X := by
    change (algebraMap k (End X) (a : k)).asHom = _
    simp [Algebra.algebraMap_eq_smul_one]
  have app : Aut.of (r.θ.app X) = F t := Aut.ext (Iso.ext (h.trans (val t).symm))
  change ((r.framing m).app X).hom = _
  rw [framing_app, app, ← map_zpow, val, Units.val_zpow_eq_zpow_val]

/-- Closing the strand with framing `m` computes `tr(θ_X^m) ∈ End(𝟙)`. -/
def framedUnknot (X : C) (m : ℤ) : End (𝟙_ C) := r.trace ((r.framing m).hom.app X)

@[simp] theorem framedUnknot_zero (X : C) : r.framedUnknot X 0 = r.trace (𝟙 X) := by
  rw [framedUnknot, framing_zero]
  rfl

/-- A presentation by a cup, `m+1` turns, a crossing and a cap.
One of the turns belongs to the ribbon trace itself. -/
theorem framedUnknot_closure (X : C) (m : ℤ) :
    (r.framedUnknot X m).asHom =
      η_ X (Xᘁ) ≫ (r.framing (m+1)).hom.app X ▷ (Xᘁ : C) ≫
        (β_ X (Xᘁ : C)).hom ≫ ε_ X (Xᘁ) := by
  rw [framedUnknot, trace_eq_closure, framing_add_app, framing_one]
  rfl

/-- An isomorphic color `X ≅ Y` has the same framed closure in every degree. -/
theorem framedUnknot_iso (e : X ≅ Y) (m : ℤ) : r.framedUnknot X m = r.framedUnknot Y m := by
  unfold framedUnknot
  rw [← r.trace_conjugate e, ← framing_naturality, e.inv_hom_id_assoc]

/-- Reversal of the oriented component replaces `X` by `Xᘁ` and preserves `m`. -/
@[simp] theorem framedUnknot_dual (X : C) (m : ℤ) :
    r.framedUnknot (Xᘁ : C) m = r.framedUnknot X m := by
  rw [framedUnknot, ← framing_mate, trace_mate]
  rfl

/-- Close the two positive crossings `β(X,Y) ≫ β(Y,X)`. -/
def positiveHopf (X Y : C) : End (𝟙_ C) :=
  r.trace ((β_ X Y).hom ≫ (β_ Y X).hom)

/-- Interchanging the two components amounts to cyclicity of `tr(β(X,Y) ≫ β(Y,X))`. -/
theorem positiveHopf_comm (X Y : C) : r.positiveHopf X Y = r.positiveHopf Y X :=
  r.trace_cyclic _ _

/-- The Hopf closure is unchanged by independent isomorphisms `X ≅ X'` and `Y ≅ Y'`. -/
theorem positiveHopf_iso {X' Y' : C} (e : X ≅ X') (f : Y ≅ Y') :
    r.positiveHopf X Y = r.positiveHopf X' Y' :=
  r.trace_doubleBraiding_iso e f

end CatLib.RibbonStructure
