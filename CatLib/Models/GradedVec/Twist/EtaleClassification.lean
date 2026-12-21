/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:55:43 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.GradedPointExistence
public import CatLib.Models.GradedVec.Twist.PointInterpolation
public import CatLib.Models.GradedVec.Twist.EtaleCondensation
public import CatLib.FusionCategory.LagrangianTransport

/-! # Connected étale algebras of the twisted graded center

Davydov–Simmons, *On Lagrangian algebras in group-theoretical braided
fusion categories*, Theorems 2.19–2.20. The orbit map of a graded point
is surjective by interpolation and split monic by simplicity of the regular
module. This gives an isomorphism of algebra objects, with no dimension
assumption on the algebra being classified.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] centerRigid FusionCategory.center
set_option backward.isDefEq.respectTransparency false

/-- When F = H, the datum is exactly the full-support extension of γ.
Indeed ε_f(g) = γ(f,g)/γ(fgf⁻¹,f) determines the entire action. -/
theorem TwistedEtaleDatum.eq_fullSupport {G D : Type*} [Group G] [CommGroup D]
    {ω : G → G → G → D} (P : TwistedEtaleDatum ω) (eq : P.F = P.H) :
    P = P.assoc.fullSupport := by
  have coef := P.transport_on_F
  obtain ⟨H,F,le,normal,γ,assoc,R,action,prod,comm⟩ := P
  change F = H at eq
  subst H
  have e : R = fun x a => γ a x / γ x (rightConjugation x a) :=
    funext fun x => funext fun a => coef x a
  subst R
  rfl

namespace TwistedGradedVec

section
universe u
variable {G k : Type u} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (L : Mon (Center (TwistedGradedVec ω h)))

/-- The orbit map of any chosen graded point of L is an algebra isomorphism. -/
def gradedPointIso [IsCommMonObj L.X] (hL : IsConnectedEtaleAlgebraObject k L.X)
    (B : GradedPoint L.X) : L ≅ (B.datum n).algebra h n := by
  let P := B.datum n
  let f : L.X ⟶ (P.algebra h n).X := B.orbitMap n
  let : IsMonHom f := B.orbitMap_isMonHom n
  have nz : ¬ Limits.IsZero (P.algebra h n).X := by
    intro z
    let : Subsingleton (𝟙_ _ ⟶ (P.algebra h n).X) := ⟨fun g l => z.eq_of_tgt g l⟩
    exact Nat.zero_ne_one ((Module.finrank_zero_of_subsingleton (R := k)).symm.trans
      (P.connected h n))
  let : IsSplitMono f := hL.splitMono f nz
  let : Epi f := B.orbitMap_epi n
  let : IsIso f := isIso_of_mono_of_epi f
  exact Mon.mkIso' (M := L.X) (N := (P.algebra h n).X) (asIso f)

/-- Every connected étale algebra is isomorphic to the coset-section algebra
of its graded point. This direction works over any algebraically closed
field of characteristic zero. -/
theorem exists_etaleDatum (hL : IsConnectedEtaleAlgebraObject k L.X) :
    ∃ P : TwistedEtaleDatum ω, Nonempty (L ≅ P.algebra h n) := by
  let := hL.1.1
  obtain ⟨B⟩ := nonempty_gradedPoint n hL
  exact ⟨B.datum n,⟨gradedPointIso h n L hL B⟩⟩

end

variable {𝕜 : Type} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜]
variable {G : Type} [Group G] [Fintype G] {ω : G → G → G → 𝕜ˣ}
    (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)
    (L : Mon (Center (TwistedGradedVec ω h)))

/-- The connected étale algebras in Z(Vec_G^ω) are precisely the algebras
A(H,F,γ,ε) for admissible F ◁ H ≤ G, up to algebra isomorphism. -/
theorem connectedEtale_iff_datum :
    IsConnectedEtaleAlgebraObject 𝕜 L.X ↔
      ∃ P : TwistedEtaleDatum ω, Nonempty (L ≅ P.algebra h n) := by
  refine ⟨exists_etaleDatum h n L,?_⟩
  rintro ⟨P,⟨e⟩⟩
  let i : (P.algebra h n).X ≅ L.X := (Mon.forget _).mapIso e.symm
  let : IsMonHom i.hom := e.inv.isMonHom_hom
  exact (P.connectedEtale h n).of_iso i

/-- Lagrangian algebras are the full-support models A(H,H,γ,ε_γ). This
classification follows from the connected étale classification and |H/F|². -/
theorem lagrangian_iff_fullSupport :
    IsLagrangianAlgebra 𝕜 L.X ↔
      ∃ (H : Subgroup G) (γ : H → H → 𝕜ˣ) (hγ : IsSubgroupAlgebraCochain ω H γ),
        Nonempty (L ≅ hγ.fullSupport.algebra h n) := by
  constructor
  · intro lag
    obtain ⟨P,⟨e⟩⟩ := (connectedEtale_iff_datum h n L).mp lag.1
    let i : L.X ≅ (P.algebra h n).X := (Mon.forget _).mapIso e
    let : IsMonHom i.hom := e.hom.isMonHom_hom
    have eq := (P.lagrangian_iff h n).mp (lag.of_iso i)
    refine ⟨P.F,P.γ,P.assoc,?_⟩
    exact congrArg (fun D : TwistedEtaleDatum ω => Nonempty (L ≅ D.algebra h n))
      (P.eq_fullSupport eq) ▸ ⟨e⟩
  · rintro ⟨H,γ,hγ,⟨e⟩⟩
    let i : (hγ.fullSupport.algebra h n).X ≅ L.X := (Mon.forget _).mapIso e.symm
    let : IsMonHom i.hom := e.inv.isMonHom_hom
    exact ((hγ.fullSupport.lagrangian_iff h n).mpr rfl).of_iso i

end TwistedGradedVec
end CatLib
