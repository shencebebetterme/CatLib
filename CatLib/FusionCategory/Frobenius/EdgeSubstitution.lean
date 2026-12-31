/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:05:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiveSubstitutions

/-! # Semisimplicity of every edge is invariant under translation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open Sphere Hodge Hodge.Weighted groupCohomology Boundary External
variable {n r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V : Type} [AddCommGroup V] [Module ℂ V] {f : FreePair}
    {D : Pencil.Chart Growth.first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
    {ρ : Representation ℂ (GroupOf r n) V} {τ : Representation ℂ (Ordered r n) V}
    {δ : GroupOf r 4 →ₜ* GroupOf r 4}


namespace Move
open Regular
variable [FiniteDimensional ℂ V]

theorem ss_conj {G : Type} [Group G] {π ψ : Representation ℂ G V}
    (u : (End ℂ V)ˣ) (e : ∀ g, u.val * π g = ψ g * u.val) :
    π.IsSemisimpleRepresentation ↔ ψ.IsSemisimpleRepresentation := by
  let L := conjugation u
  have y (g) : L (π g) = ψ g := by
    change u.val * π g * u.inv = _
    rw [e,mul_assoc,u.val_inv,mul_one]
  have eq : (Submodule.span ℂ (Set.range π)).map L.toLinearMap =
      Submodule.span ℂ (Set.range ψ) := by
    rw [Submodule.map_span,← Set.range_comp]
    exact congrArg (Submodule.span ℂ) (congrArg Set.range (funext y))
  have iso (X : End ℂ V) : L X = 0 ↔ X = 0 := by
    refine ⟨fun h => ?_,fun h => h ▸ map_zero L⟩
    have a := congrArg (fun z : End ℂ V => u.inv * z * u.val) h
    change u.inv * (u.val * X * u.inv) * u.val = u.inv * 0 * u.val at a
    rwa [← mul_assoc,← mul_assoc,u.inv_val,one_mul,mul_assoc,u.inv_val,mul_one,mul_zero,zero_mul] at a
  have tr (A B : End ℂ V) : LinearMap.trace ℂ V (L A * L B) = LinearMap.trace ℂ V (A*B) := by
    rw [← map_mul]; exact LinearMap.trace_conj _ _ _
  rw [semisimple_iff_trace_separates,semisimple_iff_trace_separates,← eq]
  constructor
  · rintro h _ ⟨X,x,rfl⟩ z
    apply (iso X).mpr
    exact h X x fun Y y => (tr Y X).symm.trans (z _ ⟨Y,y,rfl⟩)
  intro h X x z
  apply (iso X).mp
  apply h _ ⟨X,x,rfl⟩
  rintro _ ⟨Y,y,rfl⟩
  exact (tr Y X).trans (z Y y)

theorem ss_onto {G : Type} [Group G] [TopologicalSpace G] (π : Representation ℂ G V)
    {a : G →ₜ* G} (h : Surjective a) :
    Representation.IsSemisimpleRepresentation (π.comp a.toMonoidHom) ↔ π.IsSemisimpleRepresentation := by
  rw [semisimple_iff_trace_separates,semisimple_iff_trace_separates,
    show Set.range (π.comp a.toMonoidHom) = Set.range π from h.range_comp π]

theorem ss_at (a : Aligned f δ) (q : Ordered r 4 →* Ordered r n)
    {g h : GroupOf r n}
    (t : Primitive.Turn σ.toMonoidHom f g h (External.Companion.incl _ (q (Four.zero r)))
      (External.Companion.incl _ (q (Four.one r)))) (c : PlaceContinuous κ.toRingHom ρ) :
    Representation.IsSemisimpleRepresentation ((discrete (ρ.comp σ.toMonoidHom)).comp q) ↔
      Representation.IsSemisimpleRepresentation ((discrete ρ).comp q) := by
  let w := extend q
  let π := (ρ.comp σ.toMonoidHom).comp w.toMonoidHom
  let ψ := ρ.comp w.toMonoidHom
  have i : (discrete (ρ.comp σ.toMonoidHom)).comp q = discrete π :=
    MonoidHom.ext fun x => congrArg (fun z => ρ (σ z)) (extend_incl q x).symm
  have j : (discrete ρ).comp q = discrete ψ :=
    MonoidHom.ext fun x => congrArg ρ (extend_incl q x).symm
  have u : PlaceContinuous κ.toRingHom π := (c.comp σ.continuous).comp w.continuous
  have v : PlaceContinuous κ.toRingHom ψ := c.comp w.continuous
  rw [i,j,← discrete_ss u,← discrete_ss v,← ss_onto ψ a.surj]
  refine ss_conj (ρ.toHomUnits g) (fun z => ?_)
  change ρ g * ρ (σ (extend q z)) = ρ (extend q (δ z)) * ρ g
  rw [← map_mul,← map_mul,intertwines a q t]

theorem packet_edges (a : Aligned f δ) (t : Testing κ p r n D f σ)
    (c : PlaceContinuous κ.toRingHom ρ) (Q : Packets n) :
    EdgeSemisimple (discrete (ρ.comp σ.toMonoidHom)) Q ↔ EdgeSemisimple (discrete ρ) Q := by
  obtain ⟨m,b⟩ := turns t Q
  constructor <;> intro s i j k e
  · exact (ss_at a _ (b.side ⟨(i,j,k),e⟩) c).mp (s e)
  exact (ss_at a _ (b.side ⟨(i,j,k),e⟩) c).mpr (s e)

variable {D₅ : Pencil.Chart Growth.first (GroupOf r 5)} {σ₅ : GroupOf r 5 →ₜ* GroupOf r 5}
  {R : Representation ℂ (GroupOf r 5) V}

theorem edges (a : Aligned f δ) (t : Testing κ p r 5 D₅ f σ₅) (c : PlaceContinuous κ.toRingHom R) :
    EdgeSemisimple (discrete (R.comp σ₅.toMonoidHom)) Five.chart ↔
      EdgeSemisimple (discrete R) Five.chart :=
  packet_edges a t c Five.chart

end Move

end Association

end CatLib.Frobenius.Growth
