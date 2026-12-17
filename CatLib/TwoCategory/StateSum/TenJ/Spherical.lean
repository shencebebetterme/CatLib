/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:10:25 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.Front
public import CatLib.TwoCategory.StateSum.TenJ.Module
public import CatLib.TwoCategory.StateSum.Pivotal.Surface

/-! # Changing the closure of a 10j symbol

In the presence of a surface structure the sphericality test on
identity strands identifies the two closures of each pentagonator.
This applies also to every term of the complete-state expansion of
a closed diagram. It is independent of the orientation of the simplex.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ
open CategoryTheory Bicategory Gray
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
universe w v u t
variable {B : Type u} [Bicategory.{w,v} B] [Strict B] {G : MonoidStructure B}

/-- Right dual data consistent with the chosen front surface closure. -/
def bends (S : Surface G) (X : B) : Σ Y, G.DualPair X Y := ⟨_, S.positive X⟩

/-- The actual closed boundary endomorphism for a signed 4-simplex. -/
def Simplex.coupon (s : Simplex G) (o : Bool) (x : ∀ i, (s.face o i).space) :
    s.start ⟶ s.start := by
  cases o
  · exact s.negative (x .one) (x .two) (x .three) (x .four) (x .five)
  · exact s.positive (x .one) (x .two) (x .three) (x .four) (x .five)

variable {k : Type t} [Field k] [IsAlgClosed k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B] [SimpleObject G.unit]
    (S : Surface G) (h : TensorLinear k G)

theorem Simplex.form_front (s : Simplex G) (o : Bool) (x : ∀ i, (s.face o i).space) :
    s.form h (S.trace k h _ _) o x = scalar k G.unit (S.front (s.coupon o x)) := by
  cases o <;> rfl

theorem Simplex.form_back (hs : S.Spherical) (s : Simplex G) (o : Bool)
    (x : ∀ i, (s.face o i).space) :
    s.form h (S.trace k h _ _) o x = scalar k G.unit (S.back (s.coupon o x)) := by
  rw [form_front, S.spherical_iff.mp hs]

namespace Network
variable {ι σ : Type*} [Fintype ι] [Fintype σ] (N : Network G ι σ)

/-- The scalar of the canonical associated state of this fixed labelling. -/
def amplitude : k := N.frontValue S.planar h (bends S)

/-- Under the sphericality test, either source closure at each simplex
gives the same global contraction, for every choice of local bases. -/
theorem amplitude_eq_sum (hs : S.Spherical) (back : σ → Bool) [DecidableEq ι]
    {κ : ι → Type*} [∀ i, Fintype (κ i)] (b : ∀ i, Module.Basis (κ i) k (N.tetra i).Pos) :
    N.amplitude S h = ∑ a : ∀ i, κ i, ∏ u,
      let x := N.deliver (k := k) (fun i => b i (a i))
        (fun i => (N.pairing (surface S.planar h (bends S)) i).toPerfPair.symm
          ((b i).coord (a i))) u
      let w := (N.simplex u).coupon (N.pos u) x
      scalar k G.unit (if back u then S.back w else S.front w) := by
  rw [amplitude, frontValue_eq_sum _ _ _ _ b]
  refine Finset.sum_congr rfl fun a _ => Finset.prod_congr rfl fun u _ => ?_
  simp only [← S.spherical_iff.mp hs, ite_self]
  exact (N.simplex u).form_front S h _ _

end Network
end CatLib.TwoCategory.StateSum.TenJ
