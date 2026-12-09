module

public import Lib.AlgebraicGeometry.Degeneration.PeriodLattice
public import Lib.AlgebraicGeometry.Degeneration.ThetaValuation
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCore
public import Lib.AlgebraicGeometry.Degeneration.UniformizationCoreAux
public import Lib.HilbertModularForms.Geometry.Engine.Compactification.Pullback
public import Lib.HilbertModularForms.Geometry.Engine.RMTwoTorsionShift
import Mathlib.Algebra.Order.Star.Int
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Ext
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.TypeStar

/-!
# Torsion Uniformization Isomorphism, Level Lifts, 2-Torsion Points, and `H_tor` Bounds
1. `M ∣ M_tor` (`0 < M`): `W.u_F₁` induces `((Fin g → F₁ˣ) ⧸ Y)[M] ≃* A_{F₁}(F₁)[M]`.
2. Lifts `η_F₁ : T →+ Additive (A_{F₁}(F₁))` to `x_of, y_of`; constructs 2-torsion `(x2, y2)`.
3. Proves `Nat.card (rmLagrangian P he hn r) = d₀`, `x_tor` injectivity, `Nat.card H_tor ≤ d₀`, `d₀ ≤ Nat.card (ℤ^g ⧸ a.polRange)`.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Complex Limits MonoidalCategory CartesianMonoidalCategory NumberField
  Over TauCeti.AlgebraicGeometry Lib.AlgebraicGeometry.Degeneration Lib.HilbertModularForms
  Lib.HilbertModularForms.Geometry.RMModuli New New.LineBundle New.ProjSpace New.ThetaTori New.Variety New.Variety.ThetaNull
open scoped nonZeroDivisors NumberField Pointwise CategoryTheory.Obj CategoryTheory.MonObj

namespace Lib.HilbertModularForms.Geometry.Engine

/-- `M`-torsion subgroup `{x : G // x ^ M = 1}` of a group `G` whose elements commute. -/
def torsionSubgroup (G : Type*) [Group G] (hcomm : ∀ x y : G, x * y = y * x) (M : ℕ) : Subgroup G where
  carrier := {x | x ^ M = 1}; one_mem' := one_pow M
  mul_mem' {a b} ha hb := show (a * b) ^ M = 1 by rw [Commute.mul_pow (hcomm a b), ha, hb, mul_one]
  inv_mem' {a} ha := show a⁻¹ ^ M = 1 by rw [inv_pow, ha, inv_one]

private def powImageSubgroup (G : Type*) [CommGroup G] (M : ℕ) : Subgroup G where
  carrier := {y | ∃ z : G, z ^ M = y}; one_mem' := ⟨1, one_pow M⟩
  mul_mem' := by rintro _ _ ⟨z₁, rfl⟩ ⟨z₂, rfl⟩; exact ⟨z₁ * z₂, mul_pow z₁ z₂ M⟩
  inv_mem' := by rintro _ ⟨z, rfl⟩; exact ⟨z⁻¹, inv_pow z M⟩

section WitnessCore
variable {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [Field E'] [Algebra V' E'] [IsFractionRing V' E']
  {g : ℕ} {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
  {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ} {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [CharZero F₁] [Algebra E' F₁] [NormedAlgebra (DVRFrac V' E') F₁]

private lemma natCard_units_pow_eq_one_of_dvd (W : UniformizationCoreWitness (g := g) V' E' 𝒜 L_E M_tor F₁)
    (hM_tor : 0 < M_tor) {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor) : Nat.card {x : F₁ˣ // x ^ M = 1} = M := by
  classical
  obtain ⟨ζ, hζ⟩ := W.hζ_prim; obtain ⟨k, hk⟩ := hM_dvd; have hk0 : k ≠ 0 := fun h0 ↦ hM_tor.ne' (by rw [hk, h0, mul_zero])
  have hω : IsPrimitiveRoot (ζ ^ k) M := by simpa [hk, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)] using hζ.pow_of_dvd hk0 ⟨M, by rw [hk, mul_comm]⟩
  let ωu : F₁ˣ := Units.mk0 (ζ ^ k) fun h0 ↦ one_ne_zero (α := F₁) (by rw [← hω.pow_eq_one, h0, zero_pow hM.ne'])
  let p : Polynomial F₁ := Polynomial.X ^ M - 1; have hp0 : p ≠ 0 := fun h0 ↦ one_ne_zero (α := F₁) <| by simpa [p, zero_pow hM.ne'] using congrArg (Polynomial.eval 0) h0
  let toRoot : {x : F₁ˣ // x ^ M = 1} → p.roots.toFinset := fun ⟨x, hx⟩ ↦ ⟨(x : F₁), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).mpr (by simp [p, ← Units.val_pow_eq_pow_val, hx]))⟩
  have hto_inj : Function.Injective toRoot := fun _ _ h ↦ Subtype.ext (Units.ext (congrArg Subtype.val h)); have : Finite {x : F₁ˣ // x ^ M = 1} := Finite.of_injective toRoot hto_inj; let _ := Fintype.ofFinite {x : F₁ˣ // x ^ M = 1}
  have hle : Nat.card {x : F₁ˣ // x ^ M = 1} ≤ M := by
    rw [Nat.card_eq_fintype_card]; exact (Fintype.card_le_of_injective toRoot hto_inj).trans <| (Fintype.card_coe _).le.trans <|
      (Multiset.toFinset_card_le _).trans <| (Polynomial.card_roots' p).trans_eq <| by unfold p; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C]
  let fromFin : Fin M → {x : F₁ˣ // x ^ M = 1} := fun i ↦ ⟨ωu ^ (i : ℕ), Units.ext <| by rw [Units.val_pow_eq_pow_val, Units.val_one]; show ((ωu : F₁) ^ (i : ℕ)) ^ M = 1; rw [Units.val_mk0, ← pow_mul, mul_comm (i : ℕ) M, pow_mul, hω.pow_eq_one, one_pow]⟩
  have hfrom_inj : Function.Injective fromFin := fun i j h ↦ Fin.ext <| hω.pow_inj i.2 j.2 (by simpa [fromFin, ωu] using congrArg (fun z : {x : F₁ˣ // x ^ M = 1} ↦ (z.1 : F₁)) h)
  exact le_antisymm hle (by rw [Nat.card_eq_fintype_card]; exact (Fintype.card_fin M).symm.trans_le (Fintype.card_le_of_injective fromFin hfrom_inj))

private def torsionQuotMap (W : UniformizationCoreWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (M : ℕ) :
    torsionSubgroup ((Fin g → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M →* W.u_F₁.ker ⧸ powImageSubgroup W.u_F₁.ker M where
  toFun q := QuotientGroup.mk ⟨(Quotient.out q.1) ^ M, by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, QuotientGroup.out_eq']; exact q.2⟩
  map_one' := (QuotientGroup.eq_one_iff _).mpr ⟨⟨Quotient.out (1 : (Fin g → F₁ˣ) ⧸ W.u_F₁.ker), (QuotientGroup.eq_one_iff _).mp (QuotientGroup.out_eq' _)⟩, Subtype.ext (by simp)⟩
  map_mul' q₁ q₂ := by
    rw [← QuotientGroup.mk_mul, QuotientGroup.eq]; have hd : (Quotient.out (q₁.1 * q₂.1))⁻¹ * (Quotient.out q₁.1 * Quotient.out q₂.1) ∈ W.u_F₁.ker := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq', QuotientGroup.out_eq', inv_mul_cancel]
    exact ⟨⟨_, hd⟩, Subtype.ext (by simp [mul_pow, inv_pow])⟩

private lemma torsionQuotMap_apply_mk (W : UniformizationCoreWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (M : ℕ) (x : Fin g → F₁ˣ) (hx : x ^ M ∈ W.u_F₁.ker) :
    torsionQuotMap W M ⟨QuotientGroup.mk x, by change QuotientGroup.mk x ^ M = 1; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hx⟩ = QuotientGroup.mk ⟨x ^ M, hx⟩ := by
  dsimp only [torsionQuotMap, MonoidHom.coe_mk, OneHom.coe_mk]; rw [QuotientGroup.eq]
  have hd : (Quotient.out (QuotientGroup.mk (s := W.u_F₁.ker) x))⁻¹ * x ∈ W.u_F₁.ker := by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.out_eq', inv_mul_cancel]
  exact ⟨⟨_, hd⟩, Subtype.ext (by simp [mul_pow, inv_pow])⟩

private lemma torsionQuotMap_ker_and_card (W : UniformizationCoreWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (hM_tor : 0 < M_tor) {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor) :
    (∀ q : (torsionQuotMap W M).ker, ∃ t : Fin g → F₁ˣ, t ^ M = 1 ∧ QuotientGroup.mk t = q.1.1) ∧ Function.Surjective (torsionQuotMap W M) ∧
      Nat.card (torsionQuotMap W M).ker = M ^ g ∧ Nat.card (torsionSubgroup ((Fin g → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) = M ^ (2 * g) := by
  obtain ⟨eY⟩ := mulEquiv_fin_int_of_periodLattice W.b W.hb_lin W.hb_span; let f := torsionQuotMap W M
  let ι_ker : torsionSubgroup (Fin g → F₁ˣ) mul_comm M →* f.ker :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨⟨QuotientGroup.mk t, by change QuotientGroup.mk t ^ M = 1; rw [← QuotientGroup.mk_pow, ht, QuotientGroup.mk_one]⟩, by rw [MonoidHom.mem_ker, torsionQuotMap_apply_mk W M t (by rw [show t ^ M = 1 from ht]; exact one_mem _), QuotientGroup.eq_one_iff]; exact ⟨1, Subtype.ext (by simp; exact ht.symm)⟩⟩
      map_one' := Subtype.ext (Subtype.ext rfl), map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hι_bij : Function.Bijective ι_ker := ⟨(injective_iff_map_eq_one ι_ker).mpr fun ⟨t, ht⟩ h1 ↦ by
    have htY : t ∈ W.u_F₁.ker := (QuotientGroup.eq_one_iff _).mp (congrArg (fun z ↦ (z.1 : (Fin g → F₁ˣ) ⧸ W.u_F₁.ker)) h1); have het : eY ⟨t, htY⟩ ^ M = 1 := by rw [← map_pow, show (⟨t, htY⟩ : W.u_F₁.ker) ^ M = 1 from Subtype.ext ht, map_one]
    have h0 : Multiplicative.toAdd (eY ⟨t, htY⟩) = 0 := funext fun j ↦ (mul_eq_zero.mp (by simpa [toAdd_pow, toAdd_one] using congrFun (congrArg Multiplicative.toAdd het) j)).resolve_left (Nat.cast_ne_zero.mpr hM.ne')
    exact Subtype.ext (congrArg (Subtype.val : W.u_F₁.ker → Fin g → F₁ˣ) (eY.injective ((Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)).trans (map_one eY).symm))),
    fun ⟨⟨q, hq⟩, hfq⟩ ↦ by
    obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective q; have hq' : QuotientGroup.mk (s := W.u_F₁.ker) t ^ M = 1 := hq; have htM : t ^ M ∈ W.u_F₁.ker := (QuotientGroup.eq_one_iff _).mp (by rw [← QuotientGroup.mk_pow] at hq'; exact hq')
    have hfq' : f ⟨QuotientGroup.mk t, hq⟩ = 1 := hfq; rw [show f = torsionQuotMap W M from rfl, torsionQuotMap_apply_mk W M t htM, QuotientGroup.eq_one_iff] at hfq'; obtain ⟨⟨z, hzY⟩, hzpow⟩ := hfq'
    refine ⟨⟨t * z⁻¹, by change _ ^ M = 1; have hv := congrArg Subtype.val hzpow; dsimp at hv; rw [mul_pow, inv_pow, hv, mul_inv_cancel]⟩, Subtype.ext (Subtype.ext (by change QuotientGroup.mk (t * z⁻¹) = QuotientGroup.mk t; rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, (QuotientGroup.eq_one_iff _).mpr hzY, inv_one, mul_one]))⟩⟩
  have hsurj : Function.Surjective f := fun q ↦ by
    obtain ⟨k, hk⟩ := hM_dvd; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have hsub : Subgroup.closure (Set.range fun j ↦ (W.b j).1) ≤ powImageSubgroup (Fin g → F₁ˣ) M := by rw [Subgroup.closure_le]; rintro _ ⟨j, rfl⟩; choose r hr using W.hb_roots j; exact ⟨fun i ↦ r i ^ k, funext fun i ↦ by simp only [Pi.pow_apply, ← pow_mul, mul_comm k M, ← hk, hr i]⟩
    obtain ⟨t, ht⟩ := (W.hb_span ▸ hsub) y.2; exact ⟨⟨QuotientGroup.mk t, by change QuotientGroup.mk t ^ M = 1; rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact ht ▸ y.2⟩, by rw [show f = torsionQuotMap W M from rfl, torsionQuotMap_apply_mk W M t (ht ▸ y.2)]; congr 1; exact Subtype.ext ht⟩
  have hTm : Nat.card (torsionSubgroup (Fin g → F₁ˣ) mul_comm M) = M ^ g := by
    let eT : torsionSubgroup (Fin g → F₁ˣ) mul_comm M ≃ (Fin g → {x : F₁ˣ // x ^ M = 1}) := ⟨fun ⟨t, ht⟩ i ↦ ⟨t i, congr_fun ht i⟩, fun f ↦ ⟨fun i ↦ (f i).1, funext fun i ↦ (f i).2⟩, fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr eT, Nat.card_fun, natCard_units_pow_eq_one_of_dvd W hM_tor hM hM_dvd, Nat.card_fin]
  have hker_card : Nat.card f.ker = M ^ g := (Nat.card_congr (MulEquiv.ofBijective ι_ker hι_bij).symm.toEquiv).trans hTm
  have hYm : Nat.card (W.u_F₁.ker ⧸ powImageSubgroup W.u_F₁.ker M) = M ^ g := by
    have : NeZero M := ⟨hM.ne'⟩; let qm : W.u_F₁.ker →* Multiplicative (Fin g → ZMod M) := { toFun := fun y ↦ Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd (eY y) j : ZMod M)), map_one' := by ext j; simp, map_mul' := fun _ _ ↦ by rw [← ofAdd_add]; congr 1; ext j; simp }
    have hqm_surj : Function.Surjective qm := fun z ↦ ⟨eY.symm (Multiplicative.ofAdd (fun j ↦ (Multiplicative.toAdd z j).val)), Multiplicative.toAdd.injective (funext fun j ↦ by dsimp [qm]; simp)⟩
    have hqm_ker : qm.ker = powImageSubgroup W.u_F₁.ker M := by
      ext y; simp only [MonoidHom.mem_ker, Subgroup.mem_mk, qm, powImageSubgroup]; refine ⟨fun h ↦ ?_, fun ⟨z, hz⟩ ↦ Multiplicative.toAdd.injective (funext fun j ↦ by simp [← hz, ZMod.natCast_self])⟩
      choose c hc using fun j ↦ (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simpa [toAdd_one] using congr_fun (congr_arg Multiplicative.toAdd h) j)
      exact ⟨eY.symm (Multiplicative.ofAdd c), eY.injective (Multiplicative.toAdd.injective (funext fun j ↦ by simp [hc j]))⟩
    rw [← hqm_ker, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective qm hqm_surj).toEquiv, Nat.card_congr (Multiplicative.toAdd : Multiplicative (Fin g → ZMod M) ≃ (Fin g → ZMod M)), Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hQ_card : Nat.card (torsionSubgroup ((Fin g → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) = M ^ (2 * g) := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker; rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hsurj).toEquiv, hYm, hker_card, ← pow_add, ← two_mul] at h1; exact h1
  exact ⟨fun q ↦ by obtain ⟨⟨t, ht⟩, hqt⟩ := hι_bij.2 q; exact ⟨t, ht, congrArg (fun z : f.ker ↦ z.1.1) hqt⟩, hsurj, hker_card, hQ_card⟩

/-- Cardinality of `((Fin g → F₁ˣ) ⧸ W.u_F₁.ker)[M]` is `M ^ (2 * g)` for `M ∣ M_tor` (`0 < M`). -/
theorem natCard_quot_torsionSubgroup_eq (W : UniformizationCoreWitness (g := g) V' E' 𝒜 L_E M_tor F₁) (hM_tor : 0 < M_tor) {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor) :
    Nat.card (torsionSubgroup ((Fin g → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) = M ^ (2 * g) := (torsionQuotMap_ker_and_card W hM_tor hM hM_dvd).2.2.2

end WitnessCore

section FamilyContext
variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] {P : (FractionalIdeal (𝓞 F)⁰ F)ˣ}
  {p0 : ℕ} {e : F} {he : IsOddPolChoice P p0 e} {n r : ℕ} {hn : Odd n} {hr : Odd r} {hr1 : 1 < r} {i : ℕ}
  [Finite (RMLevelIndex P e (r ^ i * (r * r * n)))] {O : Type} [CommRing O] {ιO : O →+* ℂ}
  {C : RMLevelClosure P he hn hr hr1 i ιO} {X : RMConcreteFamily P he hn hr hr1 i ιO C} {w₀ : C.scheme.left}

private lemma isoAbVarBaseChangeMonHom' (arc : RMGenericArc X w₀) (E' : Type) [Field E'] [Algebra arc.E E'] :
    IsMonHom (eqToHom (abVar_baseChange_toOver_eq arc E') : (arc.abelianVariety.baseChange E').toOver ⟶
      ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj ((Over.pullback arc.genPoint).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X })).X) where
  one_hom := AbelianVariety.baseChange_one arc.abelianVariety E'; mul_hom := AbelianVariety.baseChange_mul arc.abelianVariety E'

def fiberCompGrpIso (arc : RMGenericArc X w₀) (E' F₁ : Type) [Field E'] [Field F₁] [Algebra arc.E E'] [Algebra E' F₁] :
    ((Over.pullback (Spec.algebraMap E' F₁)).mapGrp.obj ((Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj ((Over.pullback arc.genPoint).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }))) ≅
      (Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X } :=
  let G0 : Grp (Over X.U_ab.toScheme) := { X := X.A_U, grp := rmAbelianGrpObj X }
  ((Over.pullback (Spec.algebraMap E' F₁)).mapGrp.mapIso (Functor.mapGrpCompIso.symm.app G0 ≪≫ (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq (rfl : arcBaseMapE' arc E' = Spec.algebraMap arc.E E' ≫ arc.genPoint))).app G0)) ≪≫
    Functor.mapGrpCompIso.symm.app G0 ≪≫ (Functor.mapGrpNatIso (Over.pullbackCompIsoOfEq (rfl : arcBaseMapF₁ arc E' F₁ = Spec.algebraMap E' F₁ ≫ arcBaseMapE' arc E'))).app G0

/-- Group-object isomorphism from `𝒜_{F₁}` to `(Over.pullback (arcBaseMapF₁ arc E' F₁)).obj X.A_U`. -/
def fiberGrpIso (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁] [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁]
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) :
    ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) ≅
      ((Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X :=
  let gC := fiberCompGrpIso arc E' F₁
  (Over.pullback (Spec.algebraMap E' F₁)).mapIso (eA ≪≫ eqToIso (abVar_baseChange_toOver_eq arc E')) ≪≫
    ⟨gC.hom.hom.hom, gC.inv.hom.hom, congrArg (fun f ↦ f.hom.hom) gC.hom_inv_id, congrArg (fun f ↦ f.hom.hom) gC.inv_hom_id⟩

theorem isMonHom_fiberGrpIso (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁] [Algebra V' E'] [Algebra arc.E E'] [Algebra E' F₁]
    {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] (eA : (Over.pullback (Spec.algebraMap V' E')).obj 𝒜 ≅ (arc.abelianVariety.baseChange E').toOver) [IsMonHom eA.hom] :
    IsMonHom (fiberGrpIso arc eA (F₁ := F₁)).hom := by
  let G0 : Grp (Over X.U_ab.toScheme) := { X := X.A_U, grp := rmAbelianGrpObj X }; let G1 : Grp (Over (Spec (CommRingCat.of E'))) := (Over.pullback (Spec.algebraMap V' E')).mapGrp.obj { X := 𝒜 }
  let G2 : Grp (Over (Spec (CommRingCat.of E'))) := (Over.pullback (Spec.algebraMap arc.E E')).mapGrp.obj ((Over.pullback arc.genPoint).mapGrp.obj G0); have hEq := isoAbVarBaseChangeMonHom' arc E'
  have h12 : IsMonHom (eA.hom ≫ (eqToHom (abVar_baseChange_toOver_eq arc E') : (arc.abelianVariety.baseChange E').toOver ⟶ G2.X)) :=
    { one_hom := by rw [← Category.assoc, IsMonHom.one_hom (f := eA.hom), hEq.one_hom]
      mul_hom := by rw [← Category.assoc, IsMonHom.mul_hom (f := eA.hom), Category.assoc, hEq.mul_hom, ← Category.assoc, ← MonoidalCategory.tensorHom_comp_tensorHom] }
  have : IsMonHom (eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E') : G1.X ⟶ G2.X) := h12; let m1 : G1 ⟶ G2 := ⟨{ hom := eA.hom ≫ eqToHom (abVar_baseChange_toOver_eq arc E') }⟩
  have : IsMonHom ((Over.pullback (Spec.algebraMap E' F₁)).mapGrp.map m1).hom.hom := ((Over.pullback (Spec.algebraMap E' F₁)).mapGrp.map m1).hom.isMonHom_hom
  have : IsMonHom (fiberCompGrpIso arc E' F₁).hom.hom.hom := (fiberCompGrpIso arc E' F₁).hom.hom.isMonHom_hom
  show IsMonHom (((Over.pullback (Spec.algebraMap E' F₁)).mapGrp.map m1).hom.hom ≫ (fiberCompGrpIso arc E' F₁).hom.hom.hom); exact inferInstance

/-- Pullback of `X.dualLevelSections` to `𝒜_{F₁}` via `eF` is injective. -/
theorem dualLevelSectionsF₁_injective (arc : RMGenericArc X w₀) {V' E' F₁ : Type} [CommRing V'] [Field E'] [Field F₁] [Algebra V' E'] [Algebra arc.E E']
    [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
    (eF : ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) ≅
      ((Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X) [IsMonHom eF.hom] :
    let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
    let η_fib := (isGroupBaseChange_counit (O := 𝓞 F) (A := X.A_U) (arcBaseMapF₁ arc E' F₁)).pullSection.toAddMonoidHom.comp X.dualLevelSections
    Function.Injective (fun s ↦ Additive.ofMul ((η_fib s : 𝟙_ _ ⟶ _) ≫ eF.inv) : RMLevelIndex P e (r * r * n) → Additive (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁)) := by
  intro A_F₁ η_fib s₁ s₂ h; refine injective_dualLevelSections_pull arc E' F₁ ι_F₁ hι ?_
  let B_F₁ := ((Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X; let ηB (s) : 𝟙_ _ ⟶ B_F₁ := η_fib s
  have h1 : ηB s₁ ≫ eF.inv = ηB s₂ ≫ eF.inv := congrArg Additive.toMul h
  exact (calc ηB s₁ = ηB s₁ ≫ 𝟙 B_F₁ := (Category.comp_id _).symm
    _ = ηB s₁ ≫ (eF.inv ≫ eF.hom) := congrArg (ηB s₁ ≫ ·) eF.inv_hom_id.symm
    _ = (ηB s₁ ≫ eF.inv) ≫ eF.hom := (Category.assoc _ _ _).symm
    _ = (ηB s₂ ≫ eF.inv) ≫ eF.hom := congrArg (· ≫ eF.hom) h1
    _ = ηB s₂ ≫ (eF.inv ≫ eF.hom) := Category.assoc _ _ _
    _ = ηB s₂ ≫ 𝟙 B_F₁ := congrArg (ηB s₂ ≫ ·) eF.inv_hom_id
    _ = ηB s₂ := Category.comp_id _)

section WitnessedFamily
variable (arc : RMGenericArc X w₀) {V' E' : Type} [CommRing V'] [IsDomain V'] [IsDiscreteValuationRing V'] [Field E'] [Algebra V' E']
  [IsFractionRing V' E'] [Algebra arc.E E'] {𝒜 : Over (Spec (CommRingCat.of V'))} [GrpObj 𝒜] {κ : Type} [Fintype κ]
  {L_E : New.LineBundle ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜).left κ} {M_tor : ℕ} {F₁ : Type}
  [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [CharZero F₁] [Algebra E' F₁] [Algebra arc.E F₁] [IsScalarTower arc.E E' F₁]
  [NormedAlgebra (DVRFrac V' E') F₁] [IsCommMonObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))]
  (W : UniformizationCoreWitness (g := Module.finrank ℚ F) V' E' 𝒜 L_E M_tor F₁) (ι_F₁ : F₁ →+* ℂ) (hι : ι_F₁.comp (algebraMap arc.E F₁) = arc.ι)
  (eF : ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) ≅
    ((Over.pullback (arcBaseMapF₁ arc E' F₁)).mapGrp.obj { X := X.A_U, grp := rmAbelianGrpObj X }).X) [IsMonHom eF.hom] (hM_tor : 0 < M_tor)
include arc ι_F₁ hι eF hM_tor

local instance instCommGrpObjPullback : CommGrpObj ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)) := CommGrpObj.mk

/-- For `M ∣ M_tor` (`0 < M`), `W.u_F₁` restricts to a group isomorphism `((Fin g → F₁ˣ) ⧸ Y)[M] ≃* A_{F₁}(F₁)[M]`. -/
def torsionMulEquiv {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor) :
    torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M ≃*
      torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))) mul_comm M := by
  let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  let φ : torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M →* torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm M :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨QuotientGroup.kerLift W.u_F₁ q, by change QuotientGroup.kerLift W.u_F₁ q ^ M = 1; rw [← map_pow, hq, map_one]⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (map_mul _ _ _) }
  have hφ_inj : Function.Injective φ := fun _ _ h ↦ Subtype.ext (QuotientGroup.kerLift_injective W.u_F₁ (congrArg Subtype.val h)); have hQ_card := natCard_quot_torsionSubgroup_eq W hM_tor hM hM_dvd
  have : Finite (torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) := Nat.finite_of_card_ne_zero (hQ_card ▸ pow_ne_zero _ hM.ne'); obtain ⟨_, hA_le⟩ := card_torsion_grp_le_pow_two_mul_dim arc E' F₁ ι_F₁ hι A_F₁ eF hM
  let eA : torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm M ≃ {p : 𝟙_ (Over (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ M = 1} := ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have : Finite (torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm M) := Finite.of_equiv _ eA.symm; let _ := Fintype.ofFinite (torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M)
  let _ := Fintype.ofFinite (torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm M)
  have hcard_le : Fintype.card (torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm M) ≤ Fintype.card (torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) := by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, Nat.card_congr eA, hQ_card]; exact hA_le
  exact MulEquiv.ofBijective φ ⟨hφ_inj, (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, le_antisymm (Fintype.card_le_of_injective φ hφ_inj) hcard_le⟩ |>.2⟩

private lemma torsionMulEquiv_apply {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor) (q : torsionSubgroup ((Fin (Module.finrank ℚ F) → F₁ˣ) ⧸ W.u_F₁.ker) mul_comm M) :
    (torsionMulEquiv arc W ι_F₁ hι eF hM_tor hM hM_dvd q).1 = QuotientGroup.kerLift W.u_F₁ q.1 := rfl

theorem exists_uF₁_eq_of_pow_eq_one {M : ℕ} (hM : 0 < M) (hM_dvd : M ∣ M_tor)
    {p : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜))} (hp : p ^ M = 1) :
    ∃ x : Fin (Module.finrank ℚ F) → F₁ˣ, W.u_F₁ x = p ∧ x ^ M ∈ W.u_F₁.ker := by
  obtain ⟨⟨q, hq⟩, hqp⟩ := (torsionMulEquiv arc W ι_F₁ hι eF hM_tor hM hM_dvd).surjective ⟨p, hp⟩
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; exact ⟨x, congrArg Subtype.val hqp, by rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]; exact hq⟩

/-- Lifts an injective torsion homomorphism `η_F₁ : T →+ Additive (A_{F₁}(F₁))` to `x_of, y_of`. -/
theorem exists_torsion_lift {T : Type*} [AddCommGroup T] [Fintype T] (hT_dvd : Fintype.card T ∣ M_tor)
    (η_F₁ : T →+ Additive (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ ((Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)))) (hη_inj : Function.Injective η_F₁) :
    ∃ (x_of : T → Fin (Module.finrank ℚ F) → F₁ˣ) (y_of : T → W.u_F₁.ker),
      (∀ s : T, W.u_F₁ (x_of s) = (η_F₁ s).toMul) ∧ (∀ s : T, x_of s ^ Fintype.card T = (y_of s).1) ∧ Function.Injective (W.u_F₁ ∘ x_of) := by
  have hpow (s : T) : (η_F₁ s).toMul ^ Fintype.card T = 1 := congrArg Additive.toMul (by rw [← map_nsmul, card_nsmul_eq_zero, map_zero] : Fintype.card T • η_F₁ s = 0)
  choose x_of hx_u hx_ker using fun s : T ↦ exists_uF₁_eq_of_pow_eq_one arc W ι_F₁ hι eF hM_tor Fintype.card_pos hT_dvd (hpow s)
  exact ⟨x_of, fun s ↦ ⟨x_of s ^ Fintype.card T, hx_ker s⟩, hx_u, fun _ ↦ rfl, fun s₁ s₂ h ↦ hη_inj (Additive.toMul.injective ((hx_u s₁).symm.trans (h.trans (hx_u s₂))))⟩

/-- Constructs 2-torsion witnesses `(x2, y2)` covering `A_{F₁}(F₁)[2]` with `2^g` fibers over `Y ⧸ Y^2`. -/
theorem exists_twoTorsion_lift (h2_dvd : 2 ∣ M_tor) :
    let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
    ∃ (x2 : RMTwoTorsionIndex P → Fin (Module.finrank ℚ F) → F₁ˣ) (y2 : RMTwoTorsionIndex P → W.u_F₁.ker), (∀ δ, x2 δ ^ 2 = (y2 δ).1) ∧
      (∃ h2 : ∀ δ, W.u_F₁ (x2 δ) ^ 2 = 1, Function.Bijective (fun δ : RMTwoTorsionIndex P ↦ (⟨W.u_F₁ (x2 δ), h2 δ⟩ : {p : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ 2 = 1}))) ∧
      (∀ q : W.u_F₁.ker ⧸ EntireAutomorphyFactor.twoCosetSubgroup W.u_F₁.ker, Nat.card {δ : RMTwoTorsionIndex P // QuotientGroup.mk (y2 δ) = q} = 2 ^ Module.finrank ℚ F) ∧
      (∀ δ : RMTwoTorsionIndex P, y2 δ ∈ EntireAutomorphyFactor.twoCosetSubgroup W.u_F₁.ker → y2 δ = 1) := by
  classical
  let g := Module.finrank ℚ F; let Y := W.u_F₁.ker; let Q := (Fin g → F₁ˣ) ⧸ Y; let A_F₁ := (Over.pullback (Spec.algebraMap E' F₁)).obj ((Over.pullback (Spec.algebraMap V' E')).obj 𝒜)
  obtain ⟨hker_lift, hsurj, hker_card, hQ_card⟩ := torsionQuotMap_ker_and_card W hM_tor (by decide : 0 < 2) h2_dvd
  have : Finite (RMTwoTorsionIndex P) := finite_rmTwoTorsionIndex P; have : Finite (torsionSubgroup Q mul_comm 2) := Nat.finite_of_card_ne_zero (hQ_card ▸ pow_ne_zero _ (by decide))
  let _ := Fintype.ofFinite (RMTwoTorsionIndex P); let _ := Fintype.ofFinite (torsionSubgroup Q mul_comm 2); let ψ : RMTwoTorsionIndex P ≃ torsionSubgroup Q mul_comm 2 := Fintype.equivOfCardEq (by rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, card_rmTwoTorsionIndex P, hQ_card])
  let x2 : RMTwoTorsionIndex P → Fin g → F₁ˣ := fun δ ↦ if h : ψ δ ∈ (torsionQuotMap W 2).ker then (hker_lift ⟨ψ δ, h⟩).choose else Quotient.out (ψ δ).1
  have hmk_x2 (δ : RMTwoTorsionIndex P) : QuotientGroup.mk (s := Y) (x2 δ) = (ψ δ).1 := by dsimp only [x2]; split_ifs with h; exacts [(hker_lift ⟨ψ δ, h⟩).choose_spec.2, QuotientGroup.out_eq' _]
  have hx2_ker (δ : RMTwoTorsionIndex P) : x2 δ ^ 2 ∈ Y := (QuotientGroup.eq_one_iff _).mp (by change QuotientGroup.mk (s := Y) (x2 δ ^ 2) = 1; rw [QuotientGroup.mk_pow, hmk_x2 δ]; exact (ψ δ).2)
  let y2 : RMTwoTorsionIndex P → Y := fun δ ↦ ⟨x2 δ ^ 2, hx2_ker δ⟩; have h2_pow (δ : RMTwoTorsionIndex P) : W.u_F₁ (x2 δ) ^ 2 = 1 := by rw [← map_pow, ← MonoidHom.mem_ker]; exact hx2_ker δ
  let e₂ := torsionMulEquiv arc W ι_F₁ hι eF hM_tor (by decide : 0 < 2) h2_dvd; let eSub : torsionSubgroup (Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁) mul_comm 2 ≃ {p : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ 2 = 1} := ⟨fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨p, hp⟩ ↦ ⟨p, hp⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  have he_eq : (fun δ ↦ (⟨W.u_F₁ (x2 δ), h2_pow δ⟩ : {p : Over.mk (𝟙 (Spec (CommRingCat.of F₁))) ⟶ A_F₁ // p ^ 2 = 1})) = eSub ∘ e₂ ∘ ψ := funext fun δ ↦ Subtype.ext <| by change W.u_F₁ (x2 δ) = (e₂ (ψ δ)).1; rw [torsionMulEquiv_apply arc W ι_F₁ hι eF hM_tor (by decide) h2_dvd (ψ δ), ← hmk_x2 δ]; rfl
  have hsub_eq : powImageSubgroup Y 2 = EntireAutomorphyFactor.twoCosetSubgroup Y := Subgroup.ext fun y ↦ exists_congr fun z ↦ eq_comm
  have hf_eq (δ : RMTwoTorsionIndex P) : torsionQuotMap W 2 (ψ δ) = QuotientGroup.mk (s := powImageSubgroup Y 2) (y2 δ) := by have hq := torsionQuotMap_apply_mk W 2 (x2 δ) (hx2_ker δ); convert hq using 2; exact Subtype.ext (hmk_x2 δ).symm
  refine ⟨x2, y2, fun _ ↦ rfl, ⟨h2_pow, he_eq ▸ eSub.bijective.comp (e₂.bijective.comp ψ.bijective)⟩, fun q ↦ ?_, fun δ hmem ↦ ?_⟩
  · let eQ := QuotientGroup.quotientMulEquivOfEq hsub_eq; obtain ⟨q₀, hq₀⟩ := hsurj (eQ.symm q)
    have hq_fib (δ) : (QuotientGroup.mk (s := EntireAutomorphyFactor.twoCosetSubgroup Y) (y2 δ) = q) ↔ ∃ k : (torsionQuotMap W 2).ker, ψ δ = q₀ * k.1 := by
      have h1 : QuotientGroup.mk (s := EntireAutomorphyFactor.twoCosetSubgroup Y) (y2 δ) = q ↔ torsionQuotMap W 2 (ψ δ) = torsionQuotMap W 2 q₀ := by rw [hf_eq δ, hq₀]; exact ⟨fun h ↦ eQ.injective (by simpa [eQ] using h), fun h ↦ by simpa [eQ] using congrArg eQ h⟩
      rw [h1]; exact ⟨fun h ↦ ⟨⟨q₀⁻¹ * ψ δ, by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]⟩, by group⟩, fun ⟨k, hk⟩ ↦ by rw [hk, map_mul, MonoidHom.mem_ker.mp k.2, mul_one]⟩
    let eFib : {δ : RMTwoTorsionIndex P // QuotientGroup.mk (y2 δ) = q} ≃ (torsionQuotMap W 2).ker := ⟨fun ⟨δ, hδ⟩ ↦ ⟨q₀⁻¹ * ψ δ, by obtain ⟨k, hk⟩ := (hq_fib δ).mp hδ; rw [hk]; simp⟩, fun k ↦ ⟨ψ.symm (q₀ * k.1), (hq_fib _).mpr ⟨k, by simp⟩⟩, fun ⟨_, _⟩ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (Subtype.ext (by simp))⟩
    rw [Nat.card_congr eFib, hker_card]
  · have hker_mem : ψ δ ∈ (torsionQuotMap W 2).ker := by rw [MonoidHom.mem_ker, hf_eq δ, QuotientGroup.eq_one_iff]; exact hsub_eq ▸ hmem
    exact Subtype.ext (by change x2 δ ^ 2 = 1; dsimp only [x2]; split_ifs; exact (hker_lift ⟨ψ δ, hker_mem⟩).choose_spec.1)

end WitnessedFamily
end FamilyContext

section PolRangeBounds
private lemma rmDualIdeal0_mul_eq {F : Type} [Field F] [NumberField F] (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {e : F} (he0 : e ≠ 0) {N₁ N₂ : ℕ} (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) {c : F} (hc : (N₂ : F) * c = N₁) {x : F} (hx : x ∈ rmDualIdeal0 P e N₁) : c * x ∈ rmDualIdeal0 P e N₂ := by
  simp only [rmDualIdeal0, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx; have h1' : (N₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr h1; have h2' : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr h2; exact ⟨u, hu, by rw [show c * (((N₁ : F) * e)⁻¹ * u) = ((N₂ : F) * e)⁻¹ * u * ((N₂ : F) * c * (N₁ : F)⁻¹) by field_simp [he0, h1', h2'], hc, mul_inv_cancel₀ h1', mul_one]⟩

private lemma rmDualIdeal1_mul_eq {F : Type} [Field F] [NumberField F] {e : F} (he0 : e ≠ 0) {N₁ N₂ : ℕ} (h1 : N₁ ≠ 0) (h2 : N₂ ≠ 0) {c : F} (hc : (N₂ : F) * c = N₁) {x : F} (hx : x ∈ rmDualIdeal1 e N₁) : c * x ∈ rmDualIdeal1 e N₂ := by
  simp only [rmDualIdeal1, Submodule.restrictScalars_mem, FractionalIdeal.mem_coeToSubmodule, FractionalIdeal.spanSingleton_inv, FractionalIdeal.mem_singleton_mul] at hx ⊢
  obtain ⟨u, hu, rfl⟩ := hx; have h1' : (N₁ : F) ≠ 0 := Nat.cast_ne_zero.mpr h1; have h2' : (N₂ : F) ≠ 0 := Nat.cast_ne_zero.mpr h2; exact ⟨u, hu, by rw [show c * (((N₁ : F) * e)⁻¹ * u) = ((N₂ : F) * e)⁻¹ * u * ((N₂ : F) * c * (N₁ : F)⁻¹) by field_simp [he0, h1', h2'], hc, mul_inv_cancel₀ h1', mul_one]⟩

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]

/-- Cardinality of `rmLagrangian P he hn r` is `(r * r * n) ^ g * polDegree P e`. -/
theorem card_rmLagrangian (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (hr : Odd r) :
    Nat.card (rmLagrangian P he hn r) = (r * r * n) ^ Module.finrank ℚ F * polDegree P e := by
  let N := r * r * n; let N' := r * n; have hr0 := hr.pos.ne'; have hn0 := hn.pos.ne'; have hN0 : N ≠ 0 := mul_ne_zero (mul_ne_zero hr0 hr0) hn0; have hN'0 : N' ≠ 0 := mul_ne_zero hr0 hn0; have he0 : e ≠ 0 := ne_zero_of_isTotallyPositive he.2.1
  let A : AddSubgroup (RMThetaIndex P e N) := { carrier := {a | r • a = 0}, zero_mem' := smul_zero r, add_mem' := fun {a b} ha hb ↦ show r • (a + b) = 0 by rw [smul_add, ha, hb, add_zero], neg_mem' := fun {a} ha ↦ show r • (-a) = 0 by rw [smul_neg, ha, neg_zero] }
  let B : AddSubgroup (RMDualIndex1 P e N) := { carrier := {b | (r : F) * rmDualLift1 P e N b ∈ rmDualIdeal1 e n}, zero_mem' := (rmLagrangian P he hn r).zero_mem.2, add_mem' := fun {a b} ha hb ↦ ((rmLagrangian P he hn r).add_mem (x := (0, a)) (y := (0, b)) ⟨smul_zero r, ha⟩ ⟨smul_zero r, hb⟩).2, neg_mem' := fun {a} ha ↦ ((rmLagrangian P he hn r).neg_mem (x := (0, a)) ⟨smul_zero r, ha⟩).2 }
  let eL : rmLagrangian P he hn r ≃ A × B := ⟨fun ⟨⟨a, b⟩, h⟩ ↦ ⟨⟨a, h.1⟩, ⟨b, h.2⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨(a, b), ha, hb⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
  have hmulR : ∀ x ∈ rmDualIdeal0 P e N, (r : F) * x ∈ rmDualIdeal0 P e N' := fun x hx ↦ rmDualIdeal0_mul_eq P he0 hN0 hN'0 (by push_cast [N, N']; ring) hx
  let linR : rmDualIdeal0 P e N →ₗ[ℤ] RMThetaIndex P e N' :=
    { toFun := fun x ↦ Submodule.Quotient.mk ⟨(r : F) * x.1, hmulR x.1 x.2⟩, map_add' := fun _ _ ↦ (Submodule.Quotient.eq _).mpr (by change (r : F) * (_ + _) - ((r : F) * _ + (r : F) * _) ∈ rmLatIdeal0 (F := F); rw [mul_add, sub_self]; exact zero_mem _)
      map_smul' := fun c x ↦ by rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul]; apply (Submodule.Quotient.eq _).mpr; change (r : F) * ((c : ℤ) • x).1 - ((c : ℤ) • (⟨(r : F) * x.1, hmulR x.1 x.2⟩ : rmDualIdeal0 P e N')).1 ∈ rmLatIdeal0 (F := F); rw [SetLike.val_smul, SetLike.val_smul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm, sub_self]; exact zero_mem _ }
  let mulR : RMThetaIndex P e N →+ RMThetaIndex P e N' := (((rmLatIdeal0 (F := F)).submoduleOf (rmDualIdeal0 P e N)).liftQ linR fun x hx ↦ by change (Submodule.Quotient.mk ⟨(r : F) * x.1, hmulR x.1 x.2⟩ : RMThetaIndex P e N') = 0; rw [Submodule.Quotient.mk_eq_zero]; change (r : F) * x.1 ∈ rmLatIdeal0 (F := F); simpa [zsmul_eq_mul] using (rmLatIdeal0 (F := F)).smul_mem (r : ℤ) hx).toAddMonoidHom
  have hmulR_surj : Function.Surjective mulR := fun b ↦ by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b; refine ⟨Submodule.Quotient.mk ⟨(r : F)⁻¹ * y.1, rmDualIdeal0_mul_eq P he0 hN'0 hN0 (by push_cast [N, N']; field_simp [hr0]) y.2⟩, (Submodule.Quotient.eq _).mpr ?_⟩; change (r : F) * ((r : F)⁻¹ * y.1) - y.1 ∈ rmLatIdeal0 (F := F); rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hr0), sub_self]; exact zero_mem _
  have hmulR_ker : mulR.ker = A := by
    ext a; obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    change (Submodule.Quotient.mk ⟨(r : F) * x.1, _⟩ : RMThetaIndex P e N') = 0 ↔ r • (Submodule.Quotient.mk x : RMThetaIndex P e N) = 0
    rw [Submodule.Quotient.mk_eq_zero, ← natCast_zsmul (Submodule.Quotient.mk x) r, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    change (r : F) * x.1 ∈ rmLatIdeal0 (F := F) ↔ ((r : ℤ) • x).1 ∈ rmLatIdeal0 (F := F); simp
  have : Finite (RMThetaIndex P e N) := finite_rmThetaIndex P he hN0; have : Finite (RMThetaIndex P e N') := finite_rmThetaIndex P he hN'0; have hN'pos : 0 < N' ^ Module.finrank ℚ F * polDegree P e := mul_pos (pow_pos (Nat.pos_of_ne_zero hN'0) _) (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (polIndexIdeal_ne_bot_of_mem_ne_zero P he.1 he0)))
  have hA_card : Nat.card A = r ^ Module.finrank ℚ F := by have hidx := AddSubgroup.index_mul_card mulR.ker; rw [AddSubgroup.index_eq_card, Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective mulR hmulR_surj).toEquiv, hmulR_ker, card_rmThetaIndex P he hN0, card_rmThetaIndex P he hN'0] at hidx; exact mul_left_cancel₀ hN'pos.ne' (by rw [hidx]; simp only [N, N', mul_pow]; ring)
  let incl1 : RMDualIndex1 P e N' →+ RMDualIndex1 P e N := (Submodule.mapQ ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N')) ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N)) (Submodule.inclusion (rmDualIdeal_le_of_dvd P e ⟨r, by ring⟩ hN0).2) (fun _ hx ↦ hx)).toAddMonoidHom
  have hincl1_inj : Function.Injective incl1 := (injective_iff_map_eq_zero incl1).mpr fun b hb ↦ by obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b; change (Submodule.Quotient.mk ⟨y.1, _⟩ : RMDualIndex1 P e N) = 0 at hb; rw [Submodule.Quotient.mk_eq_zero] at hb ⊢; exact hb
  have hincl1_range : incl1.range = B := by
    ext b; constructor
    · rintro ⟨b', rfl⟩; obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ b'; have hdiff : rmDualLift1 P e N (incl1 (Submodule.Quotient.mk y)) - y.1 ∈ rmLatIdeal1 P := (Submodule.Quotient.eq ((rmLatIdeal1 P).submoduleOf (rmDualIdeal1 e N))).mp (Quotient.out_eq _)
      change (r : F) * rmDualLift1 P e N (incl1 (Submodule.Quotient.mk y)) ∈ rmDualIdeal1 e n; simpa [zsmul_eq_mul, mul_sub] using add_mem ((rmDualIdeal1 e n).smul_mem (r : ℤ) (rmLatIdeal1_le_rmDualIdeal1 P he.1 he0 hn0 hdiff)) (rmDualIdeal1_mul_eq he0 hN'0 hn0 (c := (r : F)) (by push_cast [N']; ring) y.2)
    · intro hb; have hrF : (r : F) ≠ 0 := Nat.cast_ne_zero.mpr hr0; exact ⟨Submodule.Quotient.mk ⟨rmDualLift1 P e N b, by simpa [inv_mul_cancel_left₀ hrF] using rmDualIdeal1_mul_eq he0 hn0 hN'0 (c := (r : F)⁻¹) (by push_cast [N']; field_simp [hr0]) hb⟩, Quotient.out_eq b⟩
  have hB_card : Nat.card B = N' ^ Module.finrank ℚ F * polDegree P e := by let eR : RMDualIndex1 P e N' ≃ incl1.range := Equiv.ofBijective incl1.rangeRestrict ⟨fun a b h ↦ hincl1_inj (congrArg Subtype.val h), fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩; rw [← hincl1_range, Nat.card_congr eR.symm]; have hL := card_rmLevelIndex P he hN'0; rw [RMLevelIndex, Nat.card_prod, card_rmThetaIndex P he hN'0, sq] at hL; exact mul_left_cancel₀ hN'pos.ne' hL
  rw [Nat.card_congr eL, Nat.card_prod, hA_card, hB_card]; simp only [N', mul_pow]; ring

theorem mem_rmLagrangian_of_nsmul_eq_zero (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e) {n r : ℕ} (hn : Odd n) (_hr : Odd r) (t : RMLevelIndex P e (r * r * n)) (ht : r • t = 0) : t ∈ rmLagrangian P he hn r := by
  have h1 : (Submodule.Quotient.mk ((r : ℤ) • Quotient.out t.2) : RMDualIndex1 P e (r * r * n)) = 0 := by rw [Submodule.Quotient.mk_smul, natCast_zsmul]; change r • Submodule.Quotient.mk (Quotient.out t.2) = 0; rw [show Submodule.Quotient.mk (Quotient.out t.2) = t.2 from Quotient.out_eq t.2]; exact congrArg Prod.snd ht
  rw [Submodule.Quotient.mk_eq_zero] at h1; exact ⟨congrArg Prod.fst ht, rmLatIdeal1_le_rmDualIdeal1 P he.1 (ne_zero_of_isTotallyPositive he.2.1) hn.pos.ne' (by simpa [rmDualLift1] using (show (r : ℤ) • (Quotient.out t.2).1 ∈ rmLatIdeal1 P from h1))⟩

/-- Subgroup `H_tor := {s : T | χ_of s ∈ a.polRange}`. -/
def torPolRangeSubgroup {g : ℕ} {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K] {Y : Subgroup (Fin g → Kˣ)}
    (a : EntireAutomorphyFactor K g Y) {T : Type*} [AddCommGroup T] (χ_of : T → Fin g → ℤ) (hχ_add : ∀ s₁ s₂ : T, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange) : AddSubgroup T where
  carrier := {s | χ_of s ∈ a.polRange}
  zero_mem' := by have h0 := hχ_add 0 0; rw [add_zero, show χ_of 0 - (χ_of 0 + χ_of 0) = -χ_of 0 by abel] at h0; exact a.polRange.neg_mem_iff.mp h0
  add_mem' {s₁ s₂} h₁ h₂ := by simpa using a.polRange.add_mem (hχ_add s₁ s₂) (a.polRange.add_mem h₁ h₂)
  neg_mem' {s} hs := by
    have h0 : χ_of 0 ∈ a.polRange := by
      have h := hχ_add 0 0; rw [add_zero, show χ_of 0 - (χ_of 0 + χ_of 0) = -χ_of 0 by abel] at h
      exact a.polRange.neg_mem_iff.mp h
    have h1 := a.polRange.sub_mem h0 (a.polRange.add_mem (hχ_add s (-s)) hs)
    rwa [add_neg_cancel, show χ_of 0 - (χ_of 0 - (χ_of s + χ_of (-s)) + χ_of s) = χ_of (-s) by abel] at h1

private lemma natCard_le_of_inj_addChar' {G H K : Type*} [Finite G] [Finite H] [AddCommGroup G] [Field K] (f : H → AddChar G K) (hf : Function.Injective f) : Nat.card H ≤ Nat.card G := by
  let _ := Fintype.ofFinite G; let _ := Fintype.ofFinite H; have hli : LinearIndependent K (fun h : H ↦ (⇑(f h).toMonoidHom : Multiplicative G → K)) := (linearIndependent_monoidHom (Multiplicative G) K).comp (fun h ↦ (f h).toMonoidHom) fun _ _ heq ↦ hf (AddChar.toMonoidHomEquiv.injective heq); simpa [Nat.card_eq_fintype_card, Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank

/-- Proves `x_tor` injectivity, `Nat.card H_tor ≤ d₀`, and `d₀ ≤ Nat.card ((Fin g → ℤ) ⧸ a.polRange)`. -/
theorem torsion_polRange_bounds (P : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {p0 : ℕ} {e : F} (he : IsOddPolChoice P p0 e)
    {n r : ℕ} (hn : Odd n) (hr : Odd r) [Fintype (rmLagrangian P he hn r)] {F₁ : Type} [NontriviallyNormedField F₁] [IsUltrametricDist F₁] [CompleteSpace F₁] [CharZero F₁]
    {Y : Subgroup (Fin (Module.finrank ℚ F) → F₁ˣ)} (a : EntireAutomorphyFactor F₁ (Module.finrank ℚ F) Y) (ha : a.IsAmple)
    (x_of : RMLevelIndex P e (r * r * n) → Fin (Module.finrank ℚ F) → F₁ˣ) (χ_of : RMLevelIndex P e (r * r * n) → Fin (Module.finrank ℚ F) → ℤ)
    (c : RMLevelIndex P e (r * r * n) → AddChar (RMLevelIndex P e (r * r * n)) F₁) (hx_inj : ∀ s₁ s₂, x_of s₁ * (x_of s₂)⁻¹ ∈ Y → s₁ = s₂)
    (hcompat : ∀ s y, evalChar (χ_of s) y.1 = evalChar (a.φ y) (x_of s)) (hχ_add : ∀ s₁ s₂, χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂) ∈ a.polRange)
    (hneg_swap : ∀ s t, c s (-t) = c t s) (h_bichar_sq_zero : ∀ s ∉ rmLagrangian P he hn r, ∑ l : rmLagrangian P he hn r, c s l.1 ^ 2 = 0)
    (h_comm : ∀ s₁ s₂, (evalChar (χ_of s₁) (x_of s₂) * (evalChar (χ_of s₂) (x_of s₁))⁻¹).val = c s₁ (2 • s₂)) :
    let H_tor := torPolRangeSubgroup a χ_of hχ_add; let d₀ := (r * r * n) ^ Module.finrank ℚ F * polDegree P e
    (∃ x_tor : H_tor → Fin (Module.finrank ℚ F) → F₁ˣ, (∀ h : H_tor, ∃ y : Y, a.φ y = χ_of h.1 ∧ x_tor h = x_of h.1 * y.1⁻¹) ∧ Function.Injective x_tor) ∧
      Nat.card H_tor ≤ d₀ ∧ d₀ ≤ Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ a.polRange) := by
  classical
  let T := RMLevelIndex P e (r * r * n); let Lg := rmLagrangian P he hn r; let H_tor := torPolRangeSubgroup a χ_of hχ_add; let d₀ := (r * r * n) ^ Module.finrank ℚ F * polDegree P e
  have hN0 : r * r * n ≠ 0 := mul_ne_zero (mul_ne_zero hr.pos.ne' hr.pos.ne') hn.pos.ne'; have hT_fin : Finite T := finite_rmLevelIndex P he hN0; have hT_card : Nat.card T = d₀ * d₀ := by rw [card_rmLevelIndex P he hN0, sq]
  have hLg_card : Nat.card Lg = d₀ := card_rmLagrangian P he hn hr; have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero (by rw [← hLg_card]; exact Nat.card_pos.ne')
  choose y_tor hy_tor using fun h : H_tor ↦ a.mem_polRange.mp h.2; let x_tor : H_tor → Fin (Module.finrank ℚ F) → F₁ˣ := fun h ↦ x_of h.1 * (y_tor h).1⁻¹
  have hx_tor_inj : Function.Injective x_tor := fun h₁ h₂ heq ↦ Subtype.ext <| hx_inj h₁.1 h₂.1 <| by
    have h_eq : x_of h₁.1 * (y_tor h₁).1⁻¹ = x_of h₂.1 * (y_tor h₂).1⁻¹ := heq
    have hm : x_of h₁.1 * (x_of h₂.1)⁻¹ = (y_tor h₁).1 * (y_tor h₂).1⁻¹ := by calc x_of h₁.1 * (x_of h₂.1)⁻¹ = (x_of h₁.1 * (y_tor h₁).1⁻¹) * (x_of h₂.1)⁻¹ * (y_tor h₁).1 := by simp [mul_left_comm, mul_comm]
      _ = (x_of h₂.1 * (y_tor h₂).1⁻¹) * (x_of h₂.1)⁻¹ * (y_tor h₁).1 := by rw [h_eq]
      _ = (y_tor h₁).1 * (y_tor h₂).1⁻¹ := by simp [mul_left_comm, mul_comm]
    exact hm ▸ Y.mul_mem (y_tor h₁).2 (Y.inv_mem (y_tor h₂).2)
  have hc_add_left (s₁ s₂ t : T) : c (s₁ + s₂) t = c s₁ t * c s₂ t := by rw [← hneg_swap t (s₁ + s₂), neg_add, (c t).map_add_eq_mul, hneg_swap, hneg_swap]
  have hc_neg_left (s t : T) : c (-s) t = (c s t)⁻¹ := by rw [← hneg_swap t (-s), neg_neg, ← hneg_swap s t, (c s).map_neg_eq_inv]
  have hc_sym (s t : T) : c s t ^ 2 = (c t s ^ 2)⁻¹ := by rw [← hneg_swap t s, (c t).map_neg_eq_inv, inv_pow]
  have hc_ne (s t : T) : c s t ≠ 0 := left_ne_zero_of_mul_eq_one (by rw [← (c s).map_add_eq_mul, add_neg_cancel, (c s).map_zero_eq_one])
  let sqChar (s : T) : T →+ Additive F₁ := { toFun := fun t ↦ Additive.ofMul (c s t ^ 2), map_zero' := by rw [(c s).map_zero_eq_one, one_pow]; rfl, map_add' := fun t₁ t₂ ↦ by rw [(c s).map_add_eq_mul, mul_pow, ofMul_mul] }
  let Φ (s : T) : AddChar T F₁ := AddChar.toAddMonoidHomEquiv.symm (sqChar s)
  let K_Lg : AddSubgroup T := { carrier := {s | ∀ l : Lg, c s l.1 ^ 2 = 1}, zero_mem' := fun l ↦ by rw [← hneg_swap l.1 0, neg_zero, (c l.1).map_zero_eq_one, one_pow], add_mem' := fun {s₁ s₂} hs₁ hs₂ l ↦ by rw [hc_add_left, mul_pow, hs₁ l, hs₂ l, one_mul], neg_mem' := fun {s} hs l ↦ by rw [hc_neg_left, inv_pow, hs l, inv_one] }
  have hK_le : K_Lg ≤ Lg := fun s hs ↦ by
    by_contra hns
    have hsum1 : ∑ _l : Lg, (1 : F₁) = (d₀ : F₁) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, hLg_card]
    exact absurd (((Finset.sum_congr rfl fun l _ ↦ (hs l : c s l.1 ^ 2 = 1)).trans hsum1).symm.trans (h_bichar_sq_zero s hns)) (Nat.cast_ne_zero.mpr hd₀_pos.ne')
  let S_ker : AddSubgroup Lg := { carrier := {l | ∀ t : T, c t l.1 ^ 2 = 1}, zero_mem' := fun t ↦ by change c t 0 ^ 2 = 1; rw [(c t).map_zero_eq_one, one_pow], add_mem' := fun {l₁ l₂} hl₁ hl₂ t ↦ by change c t (l₁.1 + l₂.1) ^ 2 = 1; rw [(c t).map_add_eq_mul, mul_pow, hl₁ t, hl₂ t, one_mul], neg_mem' := fun {l} hl t ↦ by change c t (-l.1) ^ 2 = 1; rw [(c t).map_neg_eq_inv, inv_pow, hl t, inv_one] }
  let qΨ : T ⧸ K_Lg → AddChar (Lg ⧸ S_ker) F₁ := fun q ↦ Quotient.liftOn' q (fun s ↦ AddChar.toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift S_ker ((sqChar s).comp Lg.subtype) fun l hl ↦ Additive.toMul.injective (hl s)) fun s₁ s₂ h ↦ by
    ext l; obtain ⟨l, rfl⟩ := QuotientAddGroup.mk_surjective l; have hsq : c (-s₁ + s₂) l.1 ^ 2 = 1 := ((QuotientAddGroup.leftRel_apply).mp h) l; rw [hc_add_left, hc_neg_left, mul_pow, inv_pow] at hsq
    calc c s₁ l.1 ^ 2 = c s₁ l.1 ^ 2 * ((c s₁ l.1 ^ 2)⁻¹ * c s₂ l.1 ^ 2) := by rw [hsq, mul_one]
      _ = (c s₁ l.1 ^ 2 * (c s₁ l.1 ^ 2)⁻¹) * c s₂ l.1 ^ 2 := (mul_assoc _ _ _).symm
      _ = c s₂ l.1 ^ 2 := by rw [mul_inv_cancel₀ (pow_ne_zero 2 (hc_ne s₁ l.1)), one_mul]
  have hqΨ_inj : Function.Injective qΨ := fun q₁ q₂ heq ↦ by obtain ⟨s₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁; obtain ⟨s₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂; rw [QuotientAddGroup.eq]; intro l; have h1 : c s₁ l.1 ^ 2 = c s₂ l.1 ^ 2 := DFunLike.ext_iff.mp heq (QuotientAddGroup.mk l); rw [hc_add_left, hc_neg_left, mul_pow, inv_pow, h1, inv_mul_cancel₀ (pow_ne_zero 2 (hc_ne s₂ l.1))]
  have hTK_le_d : Nat.card (T ⧸ K_Lg) ≤ d₀ := (natCard_le_of_inj_addChar' qΨ hqΨ_inj).trans (hLg_card ▸ Nat.card_le_card_of_surjective _ QuotientAddGroup.mk_surjective); have hK_le_d : Nat.card K_Lg ≤ d₀ := hLg_card ▸ Nat.card_le_card_of_injective _ (AddSubgroup.inclusion_injective hK_le)
  have hTK_mul : Nat.card (T ⧸ K_Lg) * Nat.card K_Lg = d₀ * d₀ := by rw [← AddSubgroup.index_eq_card]; exact K_Lg.index_mul_card.trans hT_card
  have hTK_eq : Nat.card (T ⧸ K_Lg) = d₀ := by nlinarith
  have hS_le : Nat.card (Lg ⧸ S_ker) * Nat.card S_ker = d₀ := by rw [← AddSubgroup.index_eq_card]; exact S_ker.index_mul_card.trans hLg_card
  have hd_le_LS : d₀ ≤ Nat.card (Lg ⧸ S_ker) := hTK_eq ▸ natCard_le_of_inj_addChar' qΨ hqΨ_inj; have hS_one : Nat.card S_ker = 1 := by nlinarith [show 0 < Nat.card S_ker from Nat.card_pos]
  have hΦ_inj : Function.Injective Φ := fun s₁ s₂ heq ↦ by
    have hs : ∀ t : T, c (-s₁ + s₂) t ^ 2 = 1 := fun t ↦ by
      have h1 : c s₁ t ^ 2 = c s₂ t ^ 2 := DFunLike.ext_iff.mp heq t
      rw [hc_add_left, hc_neg_left, mul_pow, inv_pow, h1, inv_mul_cancel₀ (pow_ne_zero 2 (hc_ne s₂ t))]
    have hmemS : (⟨-s₁ + s₂, hK_le fun l ↦ hs l.1⟩ : Lg) ∈ S_ker := fun t ↦ by rw [hc_sym, hs t, inv_one]
    have : Subsingleton S_ker := Finite.card_le_one_iff_subsingleton.mp hS_one.le
    exact neg_add_eq_zero.mp (congrArg (fun z : S_ker ↦ z.1.1) (Subsingleton.elim ⟨⟨-s₁ + s₂, _⟩, hmemS⟩ (0 : S_ker)))
  have hH_iso : ∀ s₁ s₂ : H_tor, c s₁.1 s₂.1 ^ 2 = 1 := fun s₁ s₂ ↦ by
    have h1 := h_comm s₁.1 s₂.1
    have heq : evalChar (χ_of s₁.1) (x_of s₂.1) = evalChar (χ_of s₂.1) (x_of s₁.1) := by
      rw [← hy_tor s₁, ← hy_tor s₂, ← hcompat s₂.1 (y_tor s₁), ← hcompat s₁.1 (y_tor s₂), ← hy_tor s₁, ← hy_tor s₂, a.pairing_symm]
    rw [heq, mul_inv_cancel, Units.val_one, (c s₁.1).map_nsmul_eq_pow] at h1; exact h1.symm
  let Φ_H : H_tor → AddChar (T ⧸ H_tor) F₁ := fun s ↦ AddChar.toAddMonoidHomEquiv.symm <| QuotientAddGroup.lift H_tor (sqChar s.1) fun t ht ↦ Additive.toMul.injective (hH_iso s ⟨t, ht⟩)
  have hΦ_H_inj : Function.Injective Φ_H := fun s₁ s₂ heq ↦ Subtype.ext <| hΦ_inj <| by ext t; exact DFunLike.ext_iff.mp heq (QuotientAddGroup.mk t)
  have hH_le : Nat.card H_tor ≤ d₀ := by
    have hH_mul : Nat.card (T ⧸ H_tor) * Nat.card H_tor = d₀ * d₀ := by rw [← AddSubgroup.index_eq_card]; exact H_tor.index_mul_card.trans hT_card
    have hmul : Nat.card H_tor * Nat.card H_tor ≤ d₀ * d₀ := (Nat.mul_le_mul_right _ (natCard_le_of_inj_addChar' Φ_H hΦ_H_inj)).trans_eq hH_mul; nlinarith
  let ψ_pol : T →+ ((Fin (Module.finrank ℚ F) → ℤ) ⧸ a.polRange) := { toFun := fun s ↦ QuotientAddGroup.mk (χ_of s), map_zero' := (QuotientAddGroup.eq_zero_iff _).mpr H_tor.zero_mem, map_add' := fun s₁ s₂ ↦ by rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq, show -χ_of (s₁ + s₂) + (χ_of s₁ + χ_of s₂) = -(χ_of (s₁ + s₂) - (χ_of s₁ + χ_of s₂)) by abel]; exact a.polRange.neg_mem (hχ_add s₁ s₂) }
  have hψ_ker : ψ_pol.ker = H_tor := by ext s; exact QuotientAddGroup.eq_zero_iff _
  have : Finite ((Fin (Module.finrank ℚ F) → ℤ) ⧸ a.polRange) := a.finite_quotient_polRange ha.1 ha.2.1
  have hd_le_pol : d₀ ≤ Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ a.polRange) := by
    have hT_eq : d₀ * d₀ = Nat.card ψ_pol.range * Nat.card H_tor := by rw [← hT_card, ← H_tor.index_mul_card, AddSubgroup.index_eq_card, ← hψ_ker, ← Nat.card_congr (QuotientAddGroup.quotientKerEquivRange ψ_pol).toEquiv]
    have hrng : Nat.card ψ_pol.range ≤ Nat.card ((Fin (Module.finrank ℚ F) → ℤ) ⧸ a.polRange) := Nat.card_le_card_of_injective _ Subtype.val_injective; nlinarith [show 0 < Nat.card H_tor from Nat.card_pos]
  exact ⟨⟨x_tor, fun h ↦ ⟨y_tor h, hy_tor h, rfl⟩, hx_tor_inj⟩, hH_le, hd_le_pol⟩

end PolRangeBounds
end Lib.HilbertModularForms.Geometry.Engine
