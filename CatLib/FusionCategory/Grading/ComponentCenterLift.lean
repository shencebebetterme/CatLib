/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:31:45 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ComponentCrossing
public import CatLib.FusionCategory.Finiteness.Transformations

/-!
# The coherent center action of a faithful grading

The ambient associator identifies crossing through `(m ⊗ n) ⊗ p` with
crossing through `m ⊗ (n ⊗ p)`. Choosing nonzero homogeneous objects
makes tensoring by their product faithful, so the two multiplication
maps on `T_a(T_b(T_c(Z)))` coincide. This gives a braided tensor action
on `Z(C₁)` and forces `O₃ ∈ H³(G, Inv(Z(C₁)))` to vanish.

See Etingof–Nikshych–Ostrik, *Fusion categories and homotopy theory*, §§6–8.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory BraidedAutEquivClass
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
attribute [local instance] neutralFusionCategory
variable [Fintype (SimpleClass C)] (γ : FusionGrading k C G) (hf : γ.IsFaithful)

local notation "sys" => γ.picardMultiplication hf
local notation "R" => PicardMultiplication.centerRepresentatives (sys)
local notation "B" => γ.Component 1
local notation "T" a:max => Representatives.F (R) a

local notation "cmp" => γ.componentComparisons hf

/-- Crossing the ambient associator through the central label gives
associativity of the maps `T_a ∘ T_b ≅ T_(ab)`. -/
theorem componentComparisons_associative : (cmp).Associative := by
  intro a b c
  obtain ⟨i,hi⟩ := hf c⁻¹
  obtain ⟨j,hj⟩ := hf b⁻¹
  obtain ⟨l,hl⟩ := hf a⁻¹
  let m : γ.Component c⁻¹ := ⟨i.rep, (γ.component_simple_rep _ i).mpr hi⟩
  let n : γ.Component b⁻¹ := ⟨j.rep, (γ.component_simple_rep _ j).mpr hj⟩
  let p : γ.Component a⁻¹ := ⟨l.rep, (γ.component_simple_rep _ l).mpr hl⟩
  have pos (s : SimpleClass C) : 0 < fusionFPDim k s.rep :=
    fusionFPDim_pos_of_nonzero k _ (fun z => id_nonzero s.rep (z.eq_of_src _ _))
  let : (tensorLeft (m.obj ⊗ n.obj ⊗ p.obj)).Faithful := by
    apply faithful_tensorLeft_of_nonzero k
    intro z
    have eq := fusionFPDim_of_isZero k z
    rw [fusionFPDim_tensor, fusionFPDim_tensor] at eq
    exact (mul_pos (pos i) (mul_pos (pos j) (pos l))).ne' eq
  let u : γ.inverseProduct (a := a) (b := b*c) rfl (γ.inverseProduct rfl m n) p ⟶
      γ.inverseProduct (mul_assoc a b c) m (γ.inverseProduct rfl n p) :=
    (γ.component k C (a*(b*c))⁻¹).homMk (α_ m.obj n.obj p.obj).hom
  apply Iso.ext
  apply NatTrans.ext
  funext Z
  change ((cmp).iso a b).hom.app ((T c).obj Z) ≫
      (cmp).cmp (a*b) c _ (mul_assoc a b c) Z =
    𝟙 _ ≫ (T a).map (((cmp).iso b c).hom.app Z) ≫ ((cmp).iso a (b*c)).hom.app Z
  rw [Category.id_comp]
  apply Center.ext
  apply ObjectProperty.hom_ext
  have w := γ.componentCrossing_naturality hf _ Z u
  rw [componentCrossing_product, componentCrossing_product, componentCrossing_product,
    componentCrossing_product] at w
  simp only [Representatives.Comparisons.cmp_rfl] at w
  exact crossTensorTo_compare (γ.componentCrossing hf c Z m).hom
    (γ.componentCrossing hf b ((T c).obj Z) n).hom
    (γ.componentCrossing hf a ((T b).obj ((T c).obj Z)) p).hom
    (γ.componentCrossing hf a ((T (b*c)).obj Z) p).hom
    _ _ _ _ _ (γ.componentCrossing_center hf a (((cmp).iso b c).hom.app Z) p) w

/-- The homomorphism associated to the homogeneous bimodule categories
lifts to a coherent `k`-linear braided tensor action on the neutral center. -/
def componentCenterLift : Lift (γ.componentCenterAction hf) :=
  (γ.componentComparisons_associative hf).lift

/-- The third obstruction of any faithful grading vanishes. The coefficient
group is `Inv(Z(C₁))` with its induced `G`-action. -/
theorem component_obstruction₃_eq_zero : (sys).obstruction₃ = 0 :=
  (sys).obstruction₃_eq_zero_iff.mpr ⟨cmp, γ.componentComparisons_associative hf⟩

end CatLib.FusionGrading
