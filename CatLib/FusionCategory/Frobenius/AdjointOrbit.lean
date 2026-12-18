/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 20:33:28 +08:00
-/
module

public import CatLib.FusionRing.Grading.Subgroups

/-! # The action of a based subring on the orbits of its adjoint

A label of the subring sends each adjoint orbit into a single adjoint
orbit, even on labels outside the subring. No commutativity is needed.
-/

@[expose] public section
namespace CatLib.Frobenius.Tower
open BasedRingData
variable {ι A : Type*} [Ring A] (B : BasedRingData ι A) {S : Set ι}

/-- The orbit for left multiplication by the labels of S. -/
def orbit (S : Set ι) (x : ι) : Set ι := {y | ∃ a ∈ S, B.Occurs a x y}

theorem self_mem (hu : B.IsUnital) (cl : B.IsClosedSupport S) (x : ι) : x ∈ orbit B S x := by
  obtain ⟨u,e⟩ := hu
  exact ⟨u,cl.unit (by rw [← e]; simp),(B.occurs_unit_left e _ _).mpr rfl⟩

theorem back (cl : B.IsClosedSupport S) {x y : ι} (h : y ∈ orbit B S x) :
    x ∈ orbit B S y := by
  obtain ⟨a,ha,e⟩ := h
  exact ⟨_,cl.dual ha,(B.occurs_left_dual _ _ _).mp e⟩

theorem trans (cl : B.IsClosedSupport S) {x y z : ι} (h : y ∈ orbit B S x)
    (g : z ∈ orbit B S y) : z ∈ orbit B S x := by
  obtain ⟨a,ha,xa⟩ := h
  obtain ⟨b,hb,yb⟩ := g
  obtain ⟨c,hc,e⟩ := (B.occurs_assoc b a x z).mpr ⟨y,xa,yb⟩
  exact ⟨c,cl.mul hb ha hc,e⟩

theorem orbit_eq (cl : B.IsClosedSupport S) {x y : ι} (h : y ∈ orbit B S x) :
    orbit B S y = orbit B S x :=
  Set.Subset.antisymm (fun _ => trans B cl h) (fun _ => trans B cl (back B cl h))

theorem closed_ad (S : Set ι) : B.IsClosedSupport (B.adjointSupport S) :=
  ⟨fun h => .unit h,fun h => .dual h,fun ha hb h => .mul ha hb h⟩

theorem ad_le (cl : B.IsClosedSupport S) : B.adjointSupport S ⊆ S :=
  B.generated_subset cl (by rintro _ ⟨i,hi,h⟩; exact cl.mul hi (cl.dual hi) h)

theorem closed_stage (n : ℕ) : B.IsClosedSupport (B.upperCentralSeries n) := by
  cases n with
  | zero => exact ⟨fun _ => trivial,fun _ => trivial,fun _ _ _ => trivial⟩
  | succ n => exact closed_ad B _

/-- Move an adjoint factor past a label of the subring, at the level of support. -/
theorem push_ad (hu : B.IsUnital) (cl : B.IsClosedSupport S) {t : ι}
    (ht : t ∈ B.adjointSupport S) {a y : ι} (ha : a ∈ S) (e : B.Occurs a t y) :
    y ∈ orbit B (B.adjointSupport S) a := by
  let P (u : ι) := ∀ ⦃i j⦄, i ∈ S → B.Occurs i u j → j ∈ orbit B (B.adjointSupport S) i
  have gen {i g : ι} (hi : i ∈ S) (hg : B.Occurs i (B.dual i) g) : P g := by
    intro b c hb h
    obtain ⟨r,hr,rc⟩ := (B.occurs_assoc b i (B.dual i) c).mpr ⟨g,hg,h⟩
    have hri : B.Occurs (B.dual r) b (B.dual i) := by
      have z := (B.occurs_left_dual _ _ _).mp ((B.occurs_right_dual b i r).mp hr)
      exact z
    obtain ⟨l,hl,v⟩ := (B.occurs_assoc r (B.dual r) b c).mpr ⟨_,hri,rc⟩
    exact ⟨l,Generated.of_mem ⟨r,cl.mul hb hi hr,hl⟩,v⟩
  have mul {i j k} (pi : P i) (pj : P j) (h : B.Occurs i j k) : P k := by
    intro b c hb bc
    obtain ⟨r,hr,rc⟩ := (B.occurs_assoc b i j c).mpr ⟨k,h,bc⟩
    have p := pi hb hr
    have rS : r ∈ S := by
      obtain ⟨q,hq,h⟩ := p
      exact cl.mul (ad_le B cl hq) hb h
    exact trans B (closed_ad B S) p (pj rS rc)
  have aux (u : ι) (h : u ∈ B.adjointSupport S) : P u ∧ P (B.dual u) := by
    induction h with
    | of_mem h =>
      obtain ⟨i,hi,hg⟩ := h
      have hd := (B.occurs_dual _ _ _).mpr hg
      rw [B.dual_involutive] at hd
      exact ⟨gen hi hg,gen hi hd⟩
    | @unit i hi =>
      obtain ⟨u,h⟩ := hu
      have eq : B.basis i = 1 := by
        by_cases g : i = u
        · exact g.symm ▸ h
        rw [← h,Module.Basis.repr_self,Finsupp.single_eq_of_ne g] at hi
        exact (hi rfl).elim
      have du : B.dual i = i := B.basis.injective (by rw [← B.anti_basis,eq,map_one,MulOpposite.unop_one])
      have p : P i := fun {j k} _ occ =>
        (B.occurs_unit_right eq j k).mp occ ▸ self_mem B ⟨_,eq⟩ (closed_ad B S) j
      exact ⟨p,by rwa [du]⟩
    | @dual i _ ih => simpa only [B.dual_involutive i] using And.intro ih.2 ih.1
    | mul _ _ h i j => exact ⟨mul i.1 j.1 h,mul j.2 i.2 ((B.occurs_dual _ _ _).mpr h)⟩
  exact (aux t ht).1 ha e

theorem translate (hu : B.IsUnital) (cl : B.IsClosedSupport S) {a x y u v : ι}
    (ha : a ∈ S) (xy : B.Occurs a x y) (uv : B.Occurs a u v) :
    u ∈ orbit B (B.adjointSupport S) x ↔ v ∈ orbit B (B.adjointSupport S) y := by
  have go {b x y u v : ι} (hb : b ∈ S) (xy : B.Occurs b x y) (uv : B.Occurs b u v)
      (h : u ∈ orbit B (B.adjointSupport S) x) : v ∈ orbit B (B.adjointSupport S) y := by
    obtain ⟨t,ht,hx⟩ := h
    obtain ⟨c,hc,cv⟩ := (B.occurs_assoc b t x v).mpr ⟨_,hx,uv⟩
    obtain ⟨d,hd,dc⟩ := push_ad B hu cl ht hb hc
    obtain ⟨z,hz,dv⟩ := (B.occurs_assoc d b x v).mp ⟨_,dc,cv⟩
    obtain ⟨q,hq,qz⟩ := (B.occurs_assoc b (B.dual b) y z).mpr
      ⟨x,(B.occurs_left_dual _ _ _).mp xy,hz⟩
    exact trans B (closed_ad B S) ⟨q,Generated.of_mem ⟨b,hb,hq⟩,qz⟩ ⟨d,hd,dv⟩
  exact ⟨go ha xy uv,go (cl.dual ha) ((B.occurs_left_dual _ _ _).mp xy)
    ((B.occurs_left_dual _ _ _).mp uv)⟩

end CatLib.Frobenius.Tower
