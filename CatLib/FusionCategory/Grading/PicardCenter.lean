module

public import CatLib.FusionCategory.Grading.PicardMultiplication
public import CatLib.FusionCategory.Morita.CenterObstruction

/-!
# The center action of a Brauer–Picard multiplication

A multiplication supplies the homomorphism and its representatives by
actual braided equivalences `T_g = F_{M_g}⁻¹`. Its third obstruction
vanishes precisely when these representatives admit associative monoidal
comparison isomorphisms. For a faithful grading this applies to the action
on the center of its neutral component.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BraidedAutEquivClass
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

namespace PicardMultiplication
variable (P : PicardMultiplication k G B)

/-- The original piece `M_g` is invertible by multiplication with `M_{g⁻¹}`. -/
theorem hasInverse (g : G) : (P.piece g).HasInverse :=
  ⟨P.piece g⁻¹, ⟨P.inversePair g⟩⟩

/-- The original relative products witness `[M_g][M_h] = [M_{gh}]`. -/
theorem classOf_multiplicative : InvertibleBimoduleClass.IsMultiplicative P.classOf :=
  InvertibleBimoduleClass.isMultiplicative_of (fun g => ⟨P.piece g, P.hasInverse g⟩)
    (fun g h => ⟨P.product g h⟩)

variable [IsAlgClosed k] [CharZero k]

/-- The center action on the given grading group, `g ↦ [F_{M_g}⁻¹]`. -/
def centerHom : G →* BraidedAutEquivClass k (Center B) := P.classOf_multiplicative.centerHom

/-- Choose the actual braided equivalences constructed from the pieces. -/
def centerRepresentatives : Representatives P.centerHom where
  T g := (P.hasInverse g).centerEquivalence.symm
  represents g := (InvertibleBimoduleClass.centerAction_of ⟨P.piece g, P.hasInverse g⟩).symm

/-- Use the same group in the universe of the center, as required by
the group cohomology complex. No extension of the action is involved. -/
def liftedClass (g : ULift.{u+1} G) := P.classOf g.down

omit [IsAlgClosed k] [CharZero k] in
theorem liftedClass_multiplicative : InvertibleBimoduleClass.IsMultiplicative P.liftedClass :=
  fun g h => P.classOf_multiplicative g.down h.down

/-- The same center representatives with the universe of the group lifted. -/
def liftedRepresentatives : Representatives P.liftedClass_multiplicative.centerHom where
  T g := P.centerRepresentatives.T g.down
  represents g := P.centerRepresentatives.represents g.down

/-- The obstruction `O₃ ∈ H³(G,Inv(Z(B)))` of the given multiplication. -/
def obstruction₃ := P.liftedClass_multiplicative.obstruction₃

/-- The third obstruction vanishes precisely when there are monoidal natural
isomorphisms `T_g ∘ T_h ≅ T_{gh}` satisfying associativity on the original
group, using the actual equivalences supplied by the pieces. -/
theorem obstruction₃_eq_zero_iff :
    P.obstruction₃ = 0 ↔ ∃ m : P.centerRepresentatives.Comparisons, m.Associative := by
  let ρ := P.liftedClass_multiplicative.centerHom
  have w : P.obstruction₃ = 0 ↔ ∃ m : P.liftedRepresentatives.Comparisons, m.Associative :=
    (FusionCenter.obstruction₃_eq_zero_iff_lift ρ).trans
      ((BraidedAutEquivClass.obstruction₃_eq_zero_iff_lift ρ).symm.trans
        (BraidedAutEquivClass.obstruction₃_eq_zero_iff P.liftedRepresentatives))
  rw [w]
  constructor
  · rintro ⟨m,h⟩
    let n : P.centerRepresentatives.Comparisons := {
      iso g j := m.iso (.up g) (.up j)
      monoidal g j := m.monoidal (.up g) (.up j) }
    exact ⟨n, fun a b c => h (.up a) (.up b) (.up c)⟩
  · rintro ⟨m,h⟩
    let n : P.liftedRepresentatives.Comparisons := {
      iso g j := m.iso g.down j.down
      monoidal g j := m.monoidal g.down j.down }
    exact ⟨n, fun a b c => h a.down b.down c.down⟩

end PicardMultiplication

namespace FusionGrading
open scoped Classical
variable [IsAlgClosed k] [CharZero k] [Fintype (SimpleClass B)] (δ : FusionGrading k B G)
    (hf : δ.IsFaithful)
attribute [local instance] neutralFusionCategory

/-- A faithful `G`-grading induces a homomorphism
`G → Autᵇʳ(Z(B₁))` without choosing any braiding or pivotal structure on `B`. -/
def componentCenterAction : G →* BraidedAutEquivClass k (Center (δ.Component 1)) :=
  (δ.picardMultiplication hf).centerHom

@[simp] theorem componentCenterAction_apply (g : G) :
    δ.componentCenterAction hf g = (δ.componentClass hf g).centerAction := rfl

end FusionGrading
end CatLib
