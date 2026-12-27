/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.TensorCategory.SplittingFamily.Laws
public import CatLib.TensorCategory.Semisimple.Recognition
public import CatLib.TensorCategory.Center.Semisimple.Finiteness
public import CatLib.TensorCategory.Center.Semisimple.Induction.Retract
public import CatLib.TensorCategory.Center.Semisimple.TraceAverage
public import CatLib.TensorCategory.GlobalDimPositive
public import CatLib.TensorCategory.QuantumTrace.Splitting

import CatLib.FusionCategory.Center.Pivotal

@[expose] public section
open CatLib.TensorCategory (globalDim)
attribute [local instance] CatLib.FusionCenter.centerRigid
set_option backward.isDefEq.respectTransparency false
open CatLib
/-!
# The centre of a fusion category and its global dimension

Over an algebraically closed field the centre of a fusion category of non-zero global dimension is
fusion, and its global dimension is the square of that of the category. No pivotal structure is
used: on each simple object one isomorphism with the double dual is chosen. The squared norms of
the simple objects of the centre are expanded over the simple objects of the category, and the
left trace of an average on the induced objects evaluates the sum.
-/

open CategoryTheory MonoidalCategory Limits Module

namespace CatLib.FusionCategory

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

namespace Center
open CategoryTheory.Center

open CatLib.FusionCenter (simpleDoubleDualIso)

omit [IsAlgClosed k] in
/-- The right trace of the inverse of the chosen isomorphism is a scalar. -/
theorem rightQuantumTrace_simpleDoubleDualIso (s : SimpleClass C) :
    inverseQuantumTrace (simpleDoubleDualIso k s).inv =
      endScalar k (inverseQuantumTrace (simpleDoubleDualIso k s).inv) • 𝟙 (𝟙_ C) :=
  (HasScalarEnd.smul_id _).symm

omit [IsAlgClosed k] in
/-- The left trace of the chosen isomorphism is a scalar. -/
theorem leftQuantumTrace_simpleDoubleDualIso (s : SimpleClass C) :
    quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom =
      endScalar k (quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom) • 𝟙 (𝟙_ C) :=
  (HasScalarEnd.smul_id _).symm

/-- The products of the two traces of the chosen isomorphisms sum to the global dimension. -/
theorem sum_simpleDoubleDualIso_eq_globalDim [Fintype (SimpleClass C)] :
    ∑ s : SimpleClass C, endScalar k (inverseQuantumTrace (simpleDoubleDualIso k s).inv) *
      endScalar k (quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom) = globalDim k C := by
  rw [globalDim_eq_sum_squaredNorm]
  exact Finset.sum_congr (by ext; simp) fun s _ => by
    rw [squaredNorm_eq k s.rep (simpleDoubleDualIso k s)]
    exact mul_comm _ _

/-- The centre of a fusion category of non-zero global dimension is fusion. -/
theorem isFusionCategory_of_globalDim_ne_zero (hdim : globalDim k C ≠ 0) :
    IsFusionCategory k (Center C) := by
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have hD : ∑ᶠ s : SimpleClass C, endScalar k (inverseQuantumTrace (simpleDoubleDualIso k s).inv) *
      endScalar k (quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom) ≠ 0 := by
    rwa [finsum_eq_sum_of_fintype, sum_simpleDoubleDualIso_eq_globalDim]
  have hid : (𝟙 (𝟙_ (Center C)) : 𝟙_ (Center C) ⟶ _) ≠ 0 := fun h => by
    have h' : 𝟙 (𝟙_ C) = 0 := congrArg (·.f) h
    exact (zero_ne_one : (0 : k) ≠ 1)
      ((HasScalarEnd.bijective_smul_id (X := 𝟙_ C)).1 (by simp [h']))
  have := isSemisimpleCategory k _ _ rightQuantumTrace_simpleDoubleDualIso
    leftQuantumTrace_simpleDoubleDualIso hD
  refine (isFusionCategory_iff_multifusion_scalar_unit k _).mpr ⟨?_, ?_⟩
  · exact (isMultifusionCategory_iff_finite_semisimple k _).mpr
      ⟨finite_hom_drinfeldCenter k, finite_simpleClass _ _ rightQuantumTrace_simpleDoubleDualIso
        leftQuantumTrace_simpleDoubleDualIso hD,
        fun X => (hasSimpleBiproduct_iff X).mp (HasSimpleBiproducts.decompose X)⟩
  · exact bijective_algebraMap_end_of_forall_exists_smul hid fun f =>
      ⟨endScalar k (X := 𝟙_ C) f.f, Center.Hom.ext (HasScalarEnd.smul_id (X := 𝟙_ C) f.f)⟩

omit [IsAlgClosed k] in
/-- An endomorphism of the unit of the centre has the scalar of its underlying morphism. -/
theorem endScalar_unit_f [IsFusionCategory k (Center C)]
    (f : 𝟙_ (Center C) ⟶ 𝟙_ (Center C)) :
    endScalar k f = endScalar k (X := 𝟙_ C) f.f :=
  HasScalarEnd.endScalar_eq_iff.2 (Center.Hom.ext (HasScalarEnd.smul_id (X := 𝟙_ C) f.f).symm)

/-- The global dimension of the centre is the square of that of the category. -/
theorem globalDim_eq_sq [IsFusionCategory k (Center C)] :
    globalDim k (Center C) = globalDim k C ^ 2 := by
  classical
  have := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  have := FiniteAbelianCategory.finite_simples (k := k) (C := Center C)
  let := Fintype.ofFinite (SimpleClass (Center C))
  have := IsMultifusionCategory.schur k (C := C)
  have := RingCategory.simpleUnit k (C := C)
  have := CategoryTheory.Abelian.hasFiniteBiproducts (C := C)
  have hs := isSplittingFamily_simpleRep k (C := C)
  have := IsMultifusionCategory.schur k (C := (Center C))
  have hZ := isSplittingFamily_simpleRep k (C := Center C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_nonzero _
  set δ : SimpleClass C → k :=
    fun s => endScalar k (inverseQuantumTrace (simpleDoubleDualIso k s).inv)
  set e : SimpleClass C → k := fun s => endScalar k (quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom)
  have hδ : ∀ s, inverseQuantumTrace (simpleDoubleDualIso k s).inv = δ s • 𝟙 (𝟙_ C) :=
    rightQuantumTrace_simpleDoubleDualIso
  have he : ∀ s, quantumTraceToDoubleDual (simpleDoubleDualIso k s).hom = e s • 𝟙 (𝟙_ C) :=
    leftQuantumTrace_simpleDoubleDualIso
  have hδ0 : ∀ s, δ s ≠ 0 := by
    intro s h0
    let := simple_rightDual k s.rep
    apply FusionCenter.simple_leftQuantumTrace_ne_zero k _ (dualIso (simpleDoubleDualIso k s)).symm
    apply End.ext
    change (leftQuantumTrace (rightAdjointMate (simpleDoubleDualIso k s).inv)).asHom = 0
    rw [← inverseQuantumTrace_eq_mate, hδ, h0, zero_smul]
  have hnorm : ∀ s : SimpleClass C, squaredNorm k s.rep = e s * δ s :=
    fun s => squaredNorm_eq k _ (simpleDoubleDualIso k s)
  obtain ⟨eu⟩ := SimpleClass.rep_iso (𝟙_ C)
  have hu : δ (SimpleClass.of (𝟙_ C)) •
      quantumTraceToDoubleDual (simpleDoubleDualIso k (SimpleClass.of (𝟙_ C))).hom = 𝟙 (𝟙_ C) := by
    rw [he, smul_smul, mul_comm, ← hnorm, squaredNorm_congr k eu, squaredNorm_unit, one_smul]
  choose I inc prj H using fun X : C => exists_isInduced hs eu h1 hδ hδ0 hu X
  let φ : ∀ W : SimpleClass (Center C), W.rep ≅ ((W.rep)ᘁ)ᘁ := simpleDoubleDualIso k
  let a : ∀ W : SimpleClass (Center C), W.rep.1 ≅ ((W.rep.1)ᘁ)ᘁ :=
    fun W => (Center.forget C).mapIso (φ W)
  let τ : SimpleClass (Center C) → SimpleClass C → k := fun W j =>
    LinearMap.trace k (j.rep ⟶ W.rep.1) (doubleDualConj k (simpleDoubleDualIso k j).hom (a W).inv)
  let L : SimpleClass (Center C) → k := fun W => endScalar k (quantumTraceToDoubleDual (φ W).hom)
  have hR : ∀ W, endScalar k (inverseQuantumTrace (φ W).inv) = ∑ j, τ W j * δ j := fun W => by
    rw [endScalar_unit_f]
    change endScalar k (inverseQuantumTrace (a W).inv) = _
    rw [HasScalarEnd.endScalar_eq_iff]
    rw [hs.rightQuantumTrace_eq_sum (simpleDoubleDualIso k), Finset.sum_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [hδ, smul_smul]
  have hL : ∀ j, ∑ W, τ W j * L W = (∑ i, δ i * e i) * e j := fun j => by
    let g : I j.rep ⟶ (((I j.rep)ᘁ)ᘁ : Center C) :=
      averageHom (Y := (((I j.rep)ᘁ)ᘁ : Center C)) hs h1 hδ
      (prj j.rep ≫ (simpleDoubleDualIso k j).hom ≫ rightAdjointMate (rightAdjointMate (inc j.rep)))
    have htr : ∀ W : SimpleClass (Center C),
        LinearMap.trace k (I j.rep ⟶ W.rep) (doubleDualConj k g (φ W).inv) = τ W j := fun W => by
      let Φ := (H j.rep).homEquiv h1 hδ hu W.rep
      have hconj : doubleDualConj k (simpleDoubleDualIso k j).hom (a W).inv =
          Φ.conj (doubleDualConj k g (φ W).inv) := by
        refine LinearMap.ext fun f => ?_
        obtain ⟨f, rfl⟩ := Φ.surjective f
        rw [LinearEquiv.conj_apply_apply, Φ.symm_apply_apply]
        change (simpleDoubleDualIso k j).hom ≫ ((inc j.rep ≫ f.f)ᘁ)ᘁ ≫ (a W).inv =
          inc j.rep ≫ (g ≫ (fᘁ)ᘁ ≫ (φ W).inv).f
        have hg : inc j.rep ≫ g.f = (simpleDoubleDualIso k j).hom ≫ rightAdjointMate (rightAdjointMate (inc j.rep)) :=
          incl_comp_average hs eu hu (H j.rep).braiding (Z := (((I j.rep)ᘁ)ᘁ : Center C)) _
        change _ = inc j.rep ≫ g.f ≫ (rightAdjointMate (rightAdjointMate f)).f ≫ (a W).inv
        rw [reassoc_of% hg]
        simp only [CatLib.FusionCenter.centerRightMate_underlying, comp_rightAdjointMate, Category.assoc]
      rw [show τ W j = LinearMap.trace k _ (Φ.conj (doubleDualConj k g (φ W).inv)) from
        congrArg _ hconj, LinearMap.trace_conj']
    have hsum := congrArg (endScalar k) (hZ.leftQuantumTrace_eq_sum φ g)
    calc ∑ W, τ W j * L W = endScalar k (quantumTraceToDoubleDual g) := by
          rw [hsum]
          symm
          rw [HasScalarEnd.endScalar_eq_iff, Finset.sum_smul]
          exact Finset.sum_congr rfl fun W _ => by rw [htr, mul_smul, HasScalarEnd.smul_id]
      _ = _ := by
        rw [endScalar_unit_f]
        change endScalar k (quantumTraceToDoubleDual g.f) = _
        rw [HasScalarEnd.endScalar_eq_iff]
        refine (leftQuantumTrace_average e he (I j.rep) _).trans ?_
        rw [mul_smul, ← he j]
        congr 1
        refine (leftQuantumTrace_comp (prj j.rep) _).trans ?_
        refine congrArg quantumTraceToDoubleDual ((Category.assoc _ _ _).trans ?_)
        have hip : rightAdjointMate (rightAdjointMate (inc j.rep)) ≫ rightAdjointMate (rightAdjointMate (prj j.rep)) = 𝟙 ((j.repᘁ)ᘁ : C) := by
          rw [← comp_rightAdjointMate, ← comp_rightAdjointMate, (H j.rep).incl_proj,
            rightAdjointMate_id, rightAdjointMate_id]
        exact (congrArg ((simpleDoubleDualIso k j).hom ≫ ·) hip).trans (Category.comp_id _)
  have hC : globalDim k C = ∑ i, δ i * e i := sum_simpleDoubleDualIso_eq_globalDim.symm
  calc globalDim k (Center C) = ∑ W, L W * ∑ j, τ W j * δ j := by
        rw [globalDim_eq_sum_squaredNorm]
        refine Finset.sum_congr (by ext; simp) fun W _ => ?_
        rw [← hR, squaredNorm_eq k W.rep (simpleDoubleDualIso k W)]
        rfl
    _ = ∑ j, δ j * ∑ W, τ W j * L W := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun W _ => by ring
    _ = globalDim k C ^ 2 := by
        simp only [hL]
        rw [hC, sq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring

end Center

end CatLib.FusionCategory
