/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:58:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalMonodromy
public import CatLib.FusionCategory.Frobenius.TraceFreeRigidity

/-! # Restriction in degree one and the local kernel at infinity -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ColoredBraid Sphere Boundary groupCohomology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {G H : Type} [Group G] [Group H] (A : Rep.{0} ℂ G)

/-- Restriction along a homomorphism on the fundamental groups. -/
def restrictCocycles (f : H →* G) : cocycles₁ A →ₗ[ℂ] cocycles₁ (pull A f) where
  toFun b := restrict b f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem H1π_onto : Function.Surjective (H1π A).hom :=
  fun x => H1_induction_on x fun b => ⟨b,rfl⟩

def restrictH1 (f : H →* G) : H1 A →ₗ[ℂ] H1 (pull A f) :=
  (H1π A).hom.liftOfSurjective (H1π_onto A)
    ⟨(H1π (pull A f)).hom.comp (restrictCocycles A f),by
      intro b hb
      obtain ⟨x,hx⟩ := (H1π_eq_zero_iff b).mp hb
      exact (trivialAlong_iff b f).mp ⟨x,fun y => congrFun hx (f y)⟩⟩

theorem restrictH1_apply (f : H →* G) (b : cocycles₁ A) :
    restrictH1 A f (H1π A b) = H1π (pull A f) (restrict b f) :=
  LinearMap.equivOfSurjective_apply _ _

/-- The common kernel of restriction to the images of small
punctured neighborhoods. With finite local monodromy the comparison
with middle extension in degree one is the geometric input. -/
def localKernel (N : Set (Subgroup G)) : Submodule ℂ (H1 A) :=
  ⨅ L ∈ N, LinearMap.ker (restrictH1 A L.subtype)

variable {I : Type*} {n : ℕ} {w : Fin n → I} {N : Set (Subgroup (stabilizer w))}

theorem Peripheral.rigid (h : Peripheral w N) {B : Rep.{0} ℂ (stabilizer w)}
    (p : Parabolic (twists (stabilizer w)) B) : localKernel B N = ⊥ := by
  apply bot_unique
  intro y hy
  obtain ⟨b,rfl⟩ := H1π_onto B y
  apply (Submodule.mem_bot ℂ).mpr
  apply p b
  intro g hg
  obtain ⟨L,hL,mem⟩ := h.transverse g hg
  have he : restrictH1 B L.subtype (H1π B b) = 0 :=
    ((Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hy L) hL)
  rw [restrictH1_apply] at he
  obtain ⟨x,hx⟩ := (trivialAlong_iff b _).mpr he
  exact ⟨x,(hx ⟨g,mem⟩).symm⟩

theorem Peripheral.rigid_traceZero (h : Peripheral w N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {ρ : Representation ℂ (stabilizer w) V}
    (p : Parabolic (twists (stabilizer w)) (Rep.of (ρ.linHom ρ))) :
    localKernel (Rep.of (traceZero ρ).toRepresentation) N = ⊥ :=
  h.rigid (parabolic_traceZero ρ p)

end CatLib.Frobenius.External
