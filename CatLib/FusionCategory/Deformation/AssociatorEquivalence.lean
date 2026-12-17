/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:42:12 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorBlocks

/-! # Gauge-equivalent associators give linear monoidally equivalent categories

On graded vector spaces the underlying equivalence is the identity.
The tensorator changes the basis in every multiplicity space `Vᶜₐᵦ`.
On a path the tensorators assemble into the matrix `Uₗ` or `Uᵣ`, so
monoidal coherence is exactly `Uₗ F = F' Uᵣ`.

See Etingof, Nikshych and Ostrik, *On fusion categories*, §7.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory MonoidalCategory FusionChannels Matrix Slots
open scoped Kronecker

namespace Slots
variable {R M V W : Type*} [CommSemiring R] [Fintype M]
    [AddCommMonoid V] [Module R V] [AddCommMonoid W] [Module R W]

/-- Take linear combinations of the family `v` with coefficients in row `i`. -/
def contract (A : Matrix M M R) (v : M → V) (i : M) := ∑ j, A i j • v j

theorem contract_mul (A B : Matrix M M R) (v : M → V) (i : M) :
    contract A (contract B v) i = contract (A * B) v i := by
  simp only [contract,Matrix.mul_apply,Finset.sum_smul,Finset.smul_sum,mul_smul]
  exact Finset.sum_comm

@[simp] theorem contract_one [DecidableEq M] (v : M → V) (i : M) :
    contract (1 : Matrix M M R) v i = v i := by
  simp [contract,Matrix.one_apply,ite_smul]

theorem map_contract (f : V →ₗ[R] W) (A : Matrix M M R) (v : M → V) (i : M) :
    f (contract A v i) = contract A (fun j => f (v j)) i := by
  simp [contract]

theorem contract_sum {ι : Type*} [Fintype ι] (A : Matrix M M R)
    (v : ι → M → V) (i : M) :
    contract A (fun j => ∑ t, v t j) i = ∑ t, contract A (v t) i := by
  simp only [contract,Finset.smul_sum]
  exact Finset.sum_comm

end Slots

namespace VertexGauge
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (u : N.VertexGauge k)
set_option backward.isDefEq.respectTransparency false

/-- Change basis in the tensor product, sending a pure tensor in channel
`i` to `∑ j, Uᵢⱼ • pure j` in the same graded piece. -/
def tensorator (X Y : GradedVec k I) : N.tensor X Y ⟶ N.tensor X Y :=
  hom fun c => N.desc X Y c fun a b i =>
    ∑ j, (N.vertexAction k a b c u).val i j • N.pure X Y a b c j

omit [Fintype I] in
theorem inactive (a b c : I) (i j : M) (h : ¬ N.allows a b c i) :
    (N.vertexAction k a b c u).val i j = if i = j then 1 else 0 := by
  unfold vertexAction
  split
  · change extend (fun i => N.allows a b c i) _ i j = _
    simp [extend,h]
  · exact Matrix.one_apply

theorem tensorator_pure (X Y : GradedVec k I) (a b c : I) (i : M)
    (x : Fiber X a) (y : Fiber Y b) :
    component (tensorator u X Y) c (N.pure X Y a b c i x y) =
      contract (N.vertexAction k a b c u).val (fun j => N.pure X Y a b c j x y) i := by
  by_cases h : N.allows a b c i
  · simp [tensorator,h,contract,LinearMap.sum_apply]
  · have hrow (j : M) := inactive u a b c i j h
    simp [contract,hrow,ite_smul,pure,h]

theorem tensorator_comp (v : N.VertexGauge k) (X Y : GradedVec k I) :
    tensorator u X Y ≫ tensorator v X Y = tensorator (u * v) X Y := by
  apply N.tensor_hom_ext
  intros
  simp only [component_comp,tensorator_pure,map_contract,contract_mul,map_mul,Units.val_mul]

@[simp] theorem tensorator_one (X Y : GradedVec k I) :
    tensorator (1 : N.VertexGauge k) X Y = 𝟙 _ := by
  apply N.tensor_hom_ext
  intros
  simp only [tensorator_pure,map_one,Units.val_one,contract_one,component_id]

/-- The inverse tensorator changes the basis by `U⁻¹`. -/
def tensorIso (X Y : GradedVec k I) : N.tensor X Y ≅ N.tensor X Y where
  hom := tensorator u X Y
  inv := tensorator u⁻¹ X Y
  hom_inv_id := by simp [tensorator_comp]
  inv_hom_id := by simp [tensorator_comp]

theorem natural {X Y X' Y' : GradedVec k I} (f : X ⟶ X') (g : Y ⟶ Y') :
    N.tensorHom f g ≫ tensorator u X' Y' = tensorator u X Y ≫ N.tensorHom f g := by
  apply N.tensor_hom_ext
  intros
  simp only [component_comp,tensorHom_pure,tensorator_pure,map_contract]


section Trees
variable {X Y Z : GradedVec k I} {a b c : I} (d t : I)
    (x : Fiber X a) (y : Fiber Y b) (z : Fiber Z c)

/-- All copies of a pure tensor with fixed left bracketing and channel `t`. -/
def leftFamily (N : Rules I M) (s : M × M) :
    Fiber (N.tensor (N.tensor X Y) Z) d :=
  N.pure _ Z t c d s.2 (N.pure X Y a b t s.1 x y) z

/-- All copies with fixed right bracketing and channel `t`. -/
def rightFamily (N : Rules I M) (s : M × M) :
    Fiber (N.tensor X (N.tensor Y Z)) d :=
  N.pure X _ a t d s.2 x (N.pure Y Z b c t s.1 y z)

theorem assoc_family (A : N.Recoupling k) (s : M × M) :
    component (assocHom A X Y Z) d (leftFamily d t x y z N s) =
      ∑ r, contract (A.forward a b c d t r) (rightFamily d r x y z N) s := by
  simp only [leftFamily,assocHom_pure,Path,Fintype.sum_prod_type,contract,
    Recoupling.forward,Matrix.of_apply,rightFamily]

theorem left_family (s : M × M) :
    component (N.tensorHom (tensorator u X Y) (𝟙 Z) ≫ tensorator u (N.tensor X Y) Z) d
      (leftFamily d t x y z N s) =
      contract (N.leftGauge k a b c d t u).val (leftFamily d t x y z N) s := by
  simp only [leftFamily,component_comp,tensorHom_pure,component_id,tensorator_pure,
    contract,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum,
    Fintype.sum_prod_type,← mul_smul]
  rfl

theorem right_family (s : M × M) :
    component (N.tensorHom (𝟙 X) (tensorator u Y Z) ≫ tensorator u X (N.tensor Y Z)) d
      (rightFamily d t x y z N s) =
      contract (N.rightGauge k a b c d t u).val (rightFamily d t x y z N) s := by
  simp only [rightFamily,component_comp,tensorHom_pure,component_id,tensorator_pure,
    contract,map_sum,map_smul,Finset.smul_sum,Fintype.sum_prod_type,← mul_smul]
  rfl

end Trees


/-- The tensorator associativity square is the block equation `F' Uᵣ = Uₗ F`
evaluated on pure tensors in all graded pieces. -/
theorem associativity {A B : N.Recoupling k}
    (h : ∀ a b c d t r, B.forward a b c d t r * (N.rightGauge k a b c d r u).val =
      (N.leftGauge k a b c d t u).val * A.forward a b c d t r)
    (X Y Z : GradedVec k I) :
    N.tensorHom (tensorator u X Y) (𝟙 Z) ≫ tensorator u (N.tensor X Y) Z ≫
      assocHom A X Y Z =
    assocHom B X Y Z ≫ N.tensorHom (𝟙 X) (tensorator u Y Z) ≫
      tensorator u X (N.tensor Y Z) := by
  apply N.leftTriple_hom_ext
  intro a b c d t i j x y z
  change component _ d (leftFamily d t x y z N (i,j)) =
    component _ d (leftFamily d t x y z N (i,j))
  conv_lhs =>
    rw [← Category.assoc,component_comp,left_family u d t x y z (i,j),
      map_contract]
  conv_rhs =>
    rw [component_comp,assoc_family d t x y z B (i,j),map_sum]
  simp only [assoc_family,map_contract,right_family,contract_sum,contract_mul,h]

theorem left_unitality (X : GradedVec k I) :
    (N.leftUnitor X).hom = N.tensorHom (𝟙 (N.tensorUnit k)) (𝟙 X) ≫
      tensorator u (N.tensorUnit k) X ≫ (N.leftUnitor X).hom := by
  rw [tensorHom_id,Category.id_comp]
  apply (cancel_epi (N.leftUnitor X).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_comp,leftUnitor,component_hom,tensorator_pure,vertex_left,
    Units.val_one,contract_one,leftUnitorHom_pure,unitCoeff_generator,one_smul,component_id]

theorem right_unitality (X : GradedVec k I) :
    (N.rightUnitor X).hom = N.tensorHom (𝟙 X) (𝟙 (N.tensorUnit k)) ≫
      tensorator u X (N.tensorUnit k) ≫ (N.rightUnitor X).hom := by
  rw [tensorHom_id,Category.id_comp]
  apply (cancel_epi (N.rightUnitor X).inv).mp
  rw [Iso.inv_hom_id]
  apply hom_ext
  intro c
  ext x
  simp only [component_comp,rightUnitor,component_hom,LinearMap.flip_apply,tensorator_pure,
    vertex_right,Units.val_one,contract_one,rightUnitorHom_pure,unitCoeff_generator,
    one_smul,component_id]

variable (A : N.Recoupling k)

/-- The identity on graded spaces with the basis-change tensorator gives
a linear monoidal equivalence `A.Space ≌ (u • A).Space`. -/
def equivalence : A.Space ≌ (u • A).Space := CategoryTheory.Equivalence.refl

instance equivalence_linear : (equivalence u A).functor.Linear k :=
  inferInstanceAs ((𝟭 (GradedVec k I)).Linear k)

instance equivalence_monoidal : (equivalence u A).functor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal {
    εIso := Iso.refl _
    μIso := tensorIso u
    μIso_hom_natural_left := fun {_ _} f Z => natural u f (𝟙 Z)
    μIso_hom_natural_right := fun {_ _} Z f => natural u (𝟙 Z) f
    associativity := associativity u (A := A) (B := u • A) (by
      intros
      rw [Recoupling.smul_forward,gaugeForward,changeBasis_intertwines])
    left_unitality := left_unitality u
    right_unitality := right_unitality u }

end VertexGauge

/-- A gauge orbit determines just one linear monoidal equivalence class
of the actual categories of graded vector spaces. -/
theorem Recoupling.equivalent_of_mem_orbit
    {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M] [Field k]
    {N : Rules I M} (A : N.Recoupling k) {B : N.Recoupling k}
    (h : B ∈ MulAction.orbit (N.VertexGauge k) A) :
    ∃ E : A.Space ≌ B.Space, E.functor.Linear k ∧ Nonempty E.functor.Monoidal := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨VertexGauge.equivalence u A,inferInstance,⟨inferInstance⟩⟩

end CatLib.FusionMultiplicity.Rules
