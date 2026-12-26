/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 12:25:57 +08:00
-/
module

public import CatLib.QuantumTopology.Fusion
public import CatLib.FusionCategory.Pointed.VertexReconstruction
public import CatLib.GroupTheory.AssociatorNormalization
public import CatLib.TensorCategory.Module.MoritaTensorEquivalence
public import Canon.Lemmas.TensorCat.VecG.Simples
public import Canon.Lemmas.TensorCat.VecG.Fusion

/-! # A fixed-cocycle equivalence for the two models of graded vector spaces

On a product of two degree lines the vertex is the matrix with its unique
entry equal to one. On three lines the associator of the matrix category
contributes precisely the given cocycle. CatLib's reconstruction with
vertices therefore supplies an equivalence for that very cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumTopology
open CategoryTheory MonoidalCategory TensorCat.VecG groupCohomology
open scoped Classical

variable {G k : Type} [Group G] [Field k]

theorem cocycle (ω : mulCocycles₃ G kˣ) : IsAssociatorCocycle ω.val :=
  (mem_mulCocycles₃.mp ω.property)

theorem normalized {ω : mulCocycles₃ G kˣ} (h : IsNormalizedMulCocycle₃ ω.val) :
    IsNormalizedAssociator ω.val :=
  (cocycle ω).normalized_of_middle h.2

variable (ω : mulCocycles₃ G kˣ)
local notation "M" => TensorCat.VecG k ω
local notation "L" => single k ω

def vertex (a b : G) {d : G} (p : a * b = d) : L d ≅ L a ⊗ L b :=
  monoIso (X := L d) (Y := L a ⊗ L b) (Equiv.prodPUnit PUnit).symm (fun _ => p) (fun _ => 1)

theorem vertex_hom (a b : G) {d : G} (p : a * b = d) :
    (vertex ω a b p).hom =
      mono (X := L d) (Y := L a ⊗ L b) (Equiv.prodPUnit PUnit).symm (fun _ => p)
        (fun _ => 1) := rfl

set_option backward.isDefEq.respectTransparency false in
theorem vertex_assoc (a b c : G) :
    (vertex ω (a*b) c rfl).hom ≫ (vertex ω a b rfl).hom ▷ L c ≫ (α_ (L a) (L b) (L c)).hom =
    (ω.val a b c : k) •
      ((vertex ω a (b*c) (mul_assoc a b c).symm).hom ≫ L a ◁ (vertex ω b c rfl).hom) := by
  apply hom_ext
  intro i j
  erw [vertex_hom, mat_mono_comp, mat_comp_associator_hom, mat_whiskerRight,
    mat_smul, Matrix.smul_apply, vertex_hom ω a (b*c), mat_mono_comp, mat_whiskerLeft,
    vertex_hom, vertex_hom, mat_mono_apply]
  change 1 * (1 * (ω.val a b c : k)) = (ω.val a b c : k) • (1 * (1 : k))
  simp

variable [Finite G] [IsAlgClosed k]

/-- A linear tensor equivalence taking each homogeneous line to the
one-entry matrix object of that degree. -/
theorem gradedEquivalence :
    ∃ E : TwistedGradedVec ω.val (cocycle ω) ≌ M, E.functor.Linear k ∧
      Nonempty E.functor.Monoidal ∧ ∀ a, Nonempty (E.functor.obj (GradedVec.line k a) ≅ L a) := by
  let := fusion k (M)
  let e := (simpleClassEquiv k ω).trans (labels (M)).symm
  let i (a : G) : (e a).rep ≅ L a :=
    SimpleClass.repOfIso _ ≪≫ (nonempty_out_simpleClassEquiv_iso k ω a).some
  exact PointedFusionCategory.reconstructWithVertices (L) (vertex ω) (vertex_assoc ω)
    (cocycle ω) e i (Iso.refl _)

/-- Lift the fixed-cocycle equivalence to the braided centers. -/
def gradedCenterEquivalence :
    LinearBraidedEquivalence k (Center (TwistedGradedVec ω.val (cocycle ω))) (Center (M)) := by
  let E := (gradedEquivalence ω).choose
  let lin : E.functor.Linear k := (gradedEquivalence ω).choose_spec.1
  let mon : E.functor.Monoidal := (gradedEquivalence ω).choose_spec.2.1.some
  let : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact FusionCenter.linearMapEquivalence (k := k) E.functor

end CatLib.QuantumTopology
