module

public import CatLib.TensorCategory.Condensation.SequentialTensor
public import CatLib.FusionCategory.EtaleExtensions
public import CatLib.FusionCategory.Dimension.ComplementaryRetracts
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing

/-! # Braided tensor equivalence for successive condensations

The two-stage quotient comparison is epi. For connected étale algebras,
the carrier dimension formulas show that its endpoints have the same
Frobenius–Perron dimension, making the comparison invertible.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- An epimorphism in a fusion category with equal FP dimensions at its
endpoints is invertible, since its kernel has FP dimension zero. -/
theorem isIso_of_epi_of_fusionFPDim {X Y : C} (f : X ⟶ Y) [Epi f]
    (h : fusionFPDim k X = fusionFPDim k Y) : IsIso f := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite (SimpleClass C)
  let S := ShortComplex.kernelSequence f
  have ex : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact f)
    (inferInstanceAs (Mono (kernel.ι f))) (inferInstanceAs (Epi f))
  let : Projective S.X₃ := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) _
  let s := ex.splittingOfProjective
  let b : BinaryBicone S.X₁ S.X₃ := ⟨S.X₂,s.r,S.g,S.f,s.s,s.f_r,S.zero,s.s_r,s.s_g⟩
  have eq := fusionFPDim_bicone k b s.id
  change fusionFPDim k X = fusionFPDim k (kernel f) + fusionFPDim k Y at eq
  have z : IsZero (kernel f) := by
    by_contra n
    have pos := fusionFPDim_pos_of_nonzero k (kernel f) n
    linarith
  let := Preadditive.mono_of_isZero_kernel f z
  exact isIso_of_mono_of_epi f

namespace LocalModules
namespace Sequential
variable [BraidedCategory C] (A : C) [MonObj A] [IsCommMonObj A]
  [fa : Fact (IsConnectedEtaleAlgebraObject k A)]
local instance baseFusion : BraidedFusionCategory k (LocalModules A) := braidedFusion k A fa.out
local instance baseRigid : RigidCategory (LocalModules A) := (braidedFusion k A fa.out).rigid
variable (B : CommMon (LocalModules A)) [fb : Fact (connectedEtale k (LocalModules A) B)]
local notation "V" => Functor.obj (ambientAlgebra A) B
local notation "G" => flattenLocal A B
local instance relComm : IsCommMonObj B.X := B.comm
local instance ambComm : IsCommMonObj (V).X := (V).comm

include fa fb in
omit [IsAlgClosed k] in
theorem ambientEtale : IsConnectedEtaleAlgebraObject k (V).X :=
  (ambientAlgebra_connectedEtale_iff k A fa.out.1.2 B).mpr fb.out

local instance relFusion : BraidedFusionCategory k (LocalModules B.X) := braidedFusion k B.X fb.out
local instance relRigid : RigidCategory (LocalModules B.X) := (braidedFusion k B.X fb.out).rigid
local instance ambFusion : BraidedFusionCategory k (LocalModules (V).X) :=
  braidedFusion k (V).X (ambientEtale k A B)
local instance ambRigid : RigidCategory (LocalModules (V).X) :=
  (braidedFusion k (V).X (ambientEtale k A B)).rigid

/-- Flattening preserves each object's FP dimension because
`FPdim_C(UB) = FPdim_C(A) · FPdim_{C_A⁰}(B)`. -/
theorem fpDim_flattenLocal (M : LocalModules B.X) :
    fusionFPDim k ((G).obj M) = fusionFPDim k M := by
  have hb := ambientEtale k A B
  have pos : 0 < fusionFPDim k (V).X := fusionFPDim_pos_of_nonzero k _ (by
    intro z
    let : Subsingleton (𝟙_ C ⟶ (V).X) := ⟨fun f g => z.eq_of_tgt f g⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans hb.2))
  apply mul_left_cancel₀ pos.ne'
  calc
    _ = fusionFPDim k M.obj.A.obj.A := (fpDim_carrier k (V).X hb ((G).obj M)).symm
    _ = fusionFPDim k A * fusionFPDim k M.obj.A := fpDim_carrier k A fa.out M.obj.A
    _ = _ := by
      rw [fpDim_carrier k B.X fb.out M, ← mul_assoc, ← fpDim_carrier k A fa.out B.X]
      rfl

/-- The tensor comparison from one-stage to two-stage condensation is invertible. -/
theorem isIso_flattenTensorator (M N : LocalModules B.X) : IsIso (flattenTensorator A B M N) := by
  let F := forget A
  let U := forget (V).X
  let p := RightModules.tensorQuotient M.obj N.obj
  let : IsSplitEpi p := RightModules.isSplitEpi_tensorQuotient M.obj N.obj fb.out.1.2
  let : Epi (F.map p) := inferInstance
  let q := RightModules.tensorQuotient M.obj.A.obj N.obj.A.obj
  have fac : RightModules.tensorQuotient ((G).obj M).obj ((G).obj N).obj ≫ U.map (flattenTensorator A B M N) =
      q ≫ F.map p := by
    have h := RightModules.quotient_laxImageTensorator (forget A) B M.obj N.obj
    rw [forget_tensorator] at h
    exact h
  let : Epi (q ≫ F.map p) := epi_comp _ _
  let : Epi (U.map (flattenTensorator A B M N)) := epi_of_epi_fac fac
  let := Functor.epi_of_epi_map U (f := flattenTensorator A B M N) inferInstance
  apply isIso_of_epi_of_fusionFPDim k
  rw [fusionFPDim_tensor, fpDim_flattenLocal, fpDim_flattenLocal, fpDim_flattenLocal, fusionFPDim_tensor]

/-- For connected étale `A` and local connected étale `B`, the equivalence
`(C_A⁰)_B⁰ ≌ C_{U(B)}⁰` is braided and strong monoidal (DMNO, §3.6). -/
@[instance_reducible] def sequentialBraided : (G).Braided := by
  letI : IsIso (ε (G)) := (flattenUnitIso A B).isIso_hom
  letI (M N : LocalModules B.X) : IsIso (μ (G) M N) := isIso_flattenTensorator k A B M N
  letI := Functor.Monoidal.ofLaxMonoidal (G)
  exact { (inferInstance : (G).LaxBraided), (inferInstance : (G).Monoidal) with }

end Sequential

/-- Successive condensation and condensation by the ambient algebra are
braided tensor equivalent. The equivalence sends a relative action `a`
to the actual ambient action `U(a) ∘ q`. -/
@[instance_reducible] def sequentialEquivalenceBraided [BraidedCategory C] (A : C)
    [MonObj A] [IsCommMonObj A] (hA : IsConnectedEtaleAlgebraObject k A)
    (B : CommMon (LocalModules A)) (hB : connectedEtale k (LocalModules A) B) :
    letI := braidedFusion k A hA
    letI := (braidedFusion k A hA).rigid
    letI := B.comm
    letI := ((ambientAlgebra A).obj B).comm
    (sequentialEquivalence A B).functor.Braided := by
  letI : Fact (IsConnectedEtaleAlgebraObject k A) := ⟨hA⟩
  letI : Fact (connectedEtale k (LocalModules A) B) := ⟨hB⟩
  exact Sequential.sequentialBraided k A B

end LocalModules
end CatLib
