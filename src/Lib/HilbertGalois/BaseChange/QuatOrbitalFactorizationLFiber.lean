module

public import Lib.HilbertGalois.BaseChange.QuatOrbitalFactorizationLAux
public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalProd
public import Lib.HilbertGalois.BaseChange.QuatOrbitalLocalSupport
public import Lib.HilbertGalois.BaseChange.QuatOrbitalVolume
public import Lib.HilbertGalois.BaseChange.QuatTraceSetupDef
import Lib.HilbertGalois.BaseChange.LocalUnramEllipticOrder
import Lib.HilbertGalois.BaseChange.LocalUnramTestFn
import Lib.HilbertGalois.BaseChange.LocalWildOrbitalHelpers
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTriv
import Lib.HilbertGalois.BaseChange.QuatOrbitalCharTrivAux
import Lib.HilbertGalois.BaseChange.QuatOrbitalTestFnAux1
import Lib.HilbertGalois.BaseChange.QuatOrbitalVolumeAux1
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Topology.Sheaves.Presheaf

/-! # Cast-free fiber data and algebraic preparation for `L`-side orbital factorization -/

@[expose] public section
noncomputable section

open DoubleCoset IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Lib.HilbertGalois
open scoped Quaternion Matrix nonZeroDivisors NumberField Pointwise Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange
section OrbitalFactorizationLFiber

lemma factLFib_mem_conj_smul_iff {G : Type*} [Group G] {S : Subgroup G} {g x : G} :
    x ∈ ConjAct.toConjAct g • S ↔ g⁻¹ * x * g ∈ S := by
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, (map_inv ConjAct.toConjAct g).symm, ConjAct.toConjAct_inv_smul]

lemma factLFib_smul_self {G : Type*} [Group G] {S : Subgroup G} {g : G} (hg : g ∈ S) :
    ConjAct.toConjAct g • S = S := by
  ext y; rw [factLFib_mem_conj_smul_iff]
  exact ⟨fun hy ↦ (show y = g * (g⁻¹ * y * g) * g⁻¹ by group) ▸ S.mul_mem (S.mul_mem hg hy) (S.inv_mem hg), fun hy ↦ S.mul_mem (S.mul_mem (S.inv_mem hg) hy) hg⟩

lemma factLFib_doubleCoset_relIndex_congr {G : Type*} [Group G] (H ZK : Subgroup G)
    (hcomm : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) {x y : G} (hxy : DoubleCoset.mk H ZK x = DoubleCoset.mk H ZK y) :
    H ⊓ (ConjAct.toConjAct x • ZK) = H ⊓ (ConjAct.toConjAct y • ZK) := by
  obtain ⟨h, hh, k, hk, rfl⟩ := (DoubleCoset.eq (H := H) (K := ZK)).mp hxy.symm
  ext a; simp only [Subgroup.mem_inf, factLFib_mem_conj_smul_iff]; refine and_congr_right fun ha ↦ ?_
  have hha : h⁻¹ * a * h = a := by rw [mul_assoc, hcomm a ha h hh, inv_mul_cancel_left]
  rw [show (h * y * k)⁻¹ * a * (h * y * k) = k⁻¹ * (y⁻¹ * (h⁻¹ * a * h) * y) * k by group, hha]
  exact ⟨fun hm ↦ (show y⁻¹ * a * y = k * (k⁻¹ * (y⁻¹ * a * y) * k) * k⁻¹ by group) ▸ ZK.mul_mem (ZK.mul_mem hk hm) (ZK.inv_mem hk),
    fun hm ↦ ZK.mul_mem (ZK.mul_mem (ZK.inv_mem hk) hm) hk⟩

lemma factLFib_map_inf_comap {A B : Type*} [Group A] [Group B] (φ : A →* B) (H : Subgroup A) (K : Subgroup B) :
    (H ⊓ K.comap φ).map φ = H.map φ ⊓ K := by
  ext y; simp only [Subgroup.mem_map, Subgroup.mem_inf, Subgroup.mem_comap]
  exact ⟨fun ⟨a, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨a, h1, h3⟩, h3 ▸ h2⟩, fun ⟨⟨a, h1, h3⟩, h2⟩ ↦ ⟨a, ⟨h1, h3 ▸ h2⟩, h3⟩⟩

def factLFib_doubleCoset_equiv_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (H T : Subgroup A) :
    DoubleCoset.Quotient (H : Set A) (T : Set A) ≃
      DoubleCoset.Quotient ((H.map e.toMonoidHom : Subgroup B) : Set B) ((T.map e.toMonoidHom : Subgroup B) : Set B) :=
  Quotient.congr e.toEquiv fun x y ↦ by
    simp only [DoubleCoset.rel_iff, Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
    exact ⟨fun ⟨h, hh, k, hk, hy⟩ ↦ ⟨e h, ⟨h, hh, rfl⟩, e k, ⟨k, hk, rfl⟩, show e y = e h * e x * e k by rw [← map_mul, ← map_mul, hy]⟩,
      fun ⟨_, ⟨h, hh, rfl⟩, _, ⟨k, hk, rfl⟩, hy⟩ ↦ ⟨h, hh, k, hk, e.injective (by simpa [map_mul] using hy)⟩⟩

lemma factLFib_relIndex_inf_map_of_mulEquiv {A B : Type*} [Group A] [Group B] (e : A ≃* B) (Z H T : Subgroup A) :
    (Z.map e.toMonoidHom).relIndex (H.map e.toMonoidHom ⊓ T.map e.toMonoidHom) = Z.relIndex (H ⊓ T) := by
  rw [← Subgroup.map_inf _ _ _ e.injective, Subgroup.relIndex_map_map_of_injective _ _ e.injective]

lemma factLFib_fun_doubleCoset_out {G R : Type*} [Group G] (σ : G →* G) (F : G → R) (H K : Subgroup G) (δ x : G)
    (hH : ∀ h ∈ H, h⁻¹ * δ * σ h = δ) (hK : ∀ y, ∀ k ∈ K, F (k⁻¹ * y * σ k) = F y) :
    F ((DoubleCoset.mk H K x).out⁻¹ * δ * σ (DoubleCoset.mk H K x).out) = F (x⁻¹ * δ * σ x) := by
  obtain ⟨h₀, hh₀, k₀, hk₀, hq_eq⟩ := DoubleCoset.mk_out_eq_mul H K x
  have htc : (h₀ * x * k₀)⁻¹ * δ * σ (h₀ * x * k₀) = k₀⁻¹ * (x⁻¹ * δ * σ x) * σ k₀ := by
    simp only [mul_inv_rev, map_mul, mul_assoc]
    rw [show h₀⁻¹ * (δ * (σ h₀ * (σ x * σ k₀))) = δ * (σ x * σ k₀) by rw [← mul_assoc, ← mul_assoc, hH h₀ hh₀]]
  rw [hq_eq, htc]; exact hK _ k₀ hk₀

lemma factLFib_gl_map_scalar {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : Rˣ) :
    Matrix.GeneralLinearGroup.map f (Matrix.GeneralLinearGroup.scalar (Fin 2) z) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.map f.toMonoidHom z) :=
  Units.ext <| Matrix.ext fun r c ↦ by fin_cases r <;> fin_cases c <;> simp

lemma factLFib_nonsplit_unique_place {F L : Type} [Field F] [Field L] [Algebra F L] (σ : L ≃ₐ[F] L)
    {u : New.FinPlace F} (hns : ¬ ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u) :
    ∃ w : New.FinPlace L, w.below F = u ∧ (∀ w' : New.FinPlace L, w'.below F = u → w' = w) ∧ New.FinPlace.comap σ.toRingHom w = w := by
  obtain ⟨w, hw⟩ := New.FinPlace.comap_surjective (algebraMap F L) u
  have huniq : ∀ w' : New.FinPlace L, w'.below F = u → w' = w := fun w' hw' ↦ by_contra fun hne ↦ hns ⟨w', w, hne, hw', hw⟩
  exact ⟨w, hw, huniq, huniq _ ((charTrivAux_comap_below_eq σ w).trans hw)⟩

section FieldHelpers
variable {F : Type} [Field F] [NumberField F]
lemma factLFib_zk_pi_sup_eq {u : New.FinPlace F} {m : ℕ} (K : Subgroup (GL (Fin 2) (New.LocField u))) :
    Subgroup.pi Set.univ (fun _ : Fin m ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin m ↦ K) = Subgroup.pi Set.univ (fun _ : Fin m ↦ locCenter u ⊔ K) := by
  refine le_antisymm (sup_le (fun _ hf _ hi ↦ Subgroup.mem_sup_left (hf _ hi)) (fun _ hf _ hi ↦ Subgroup.mem_sup_right (hf _ hi))) fun f hf ↦ ?_
  choose z k hk hf_eq using fun i ↦ mem_locCenter_sup_iff.mp (hf i (Set.mem_univ i))
  rw [show f = (fun i ↦ Matrix.GeneralLinearGroup.scalar (Fin 2) (z i)) * k from funext hf_eq]
  exact Subgroup.mul_mem _ (Subgroup.mem_sup_left fun i _ ↦ ⟨z i, rfl⟩) (Subgroup.mem_sup_right fun i _ ↦ hk i)

lemma factLFib_locCentralizer_comm {u : New.FinPlace F} (γ : GL (Fin 2) (New.LocField u)) (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) :
    ∀ a ∈ locCentralizer γ, ∀ b ∈ locCentralizer γ, a * b = b * a := fun a ha b hb ↦ by
  have hc (t : GL (Fin 2) (New.LocField u)) (ht : t ∈ locCentralizer γ) : ∃ c r, t.val = c • 1 + r • γ.val :=
    (regular_centralizer_eq_span γ hreg t.val).mp <| congrArg Units.val <| by calc t * γ = t * (t⁻¹ * γ * t) := by rw [(ht : t⁻¹ * γ * t = γ)]
      _ = γ * t := by group
  obtain ⟨ca, ra, ha'⟩ := hc a ha; obtain ⟨cb, rb, hb'⟩ := hc b hb; refine Units.ext (Matrix.ext fun i j ↦ ?_)
  simp only [Units.val_mul, ha', hb', Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

lemma factLFib_twisted_comm_of_map {G : Type*} [Group G] {u : New.FinPlace F} {γ : GL (Fin 2) (New.LocField u)}
    (hreg : γ.val.trace ^ 2 ≠ 4 * γ.val.det) {φ : GL (Fin 2) (New.LocField u) →* G} {H : Subgroup G} (hH : H = (locCentralizer γ).map φ) :
    ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := fun a ha b hb ↦ by
  rw [hH] at ha hb; obtain ⟨a', ha', rfl⟩ := ha; obtain ⟨b', hb', rfl⟩ := hb; rw [← map_mul, ← map_mul, factLFib_locCentralizer_comm γ hreg a' ha' b' hb']

lemma factLFib_diagEmb_eq_scalarAdelic (D : QuatAlg F) (a : Fˣ) :
    D.diagEmb (Units.map (algebraMap F D.Carrier).toMonoidHom a) = D.scalarAdelic (New.principalIdele a) :=
  Units.ext (QuaternionAlgebra.ext rfl (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap])
    (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]) (by simp [QuatAlg.diagEmb, QuatAlg.scalarAdelic, quatMap]))

lemma factLFib_evalAt_joint_inj (D : QuatAlg F) {a b : D.QuatAdelic} (h : ∀ u : New.FinPlace F, D.evalAt u a = D.evalAt u b) : a = b := by
  refine Units.ext (QuaternionAlgebra.ext ?_ ?_ ?_ ?_) <;> (ext1 u; first
    | exact congrArg (fun z : (D.atFinPlace u)ˣ ↦ z.val.re) (h u) | exact congrArg (fun z : (D.atFinPlace u)ˣ ↦ z.val.imI) (h u)
    | exact congrArg (fun z : (D.atFinPlace u)ˣ ↦ z.val.imJ) (h u) | exact congrArg (fun z : (D.atFinPlace u)ˣ ↦ z.val.imK) (h u))
end FieldHelpers

variable {F L : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F]
  [Field L] [NumberField L] [NumberField.IsTotallyReal L] [Algebra F L]
  {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} {O' : Type} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ}
  {v : New.FinPlace F} {Q : QuatOrdinaryData ℓ F k O' ι v}
  {p : ℕ} {σ : L ≃ₐ[F] L} {w_v : New.FinPlace L} {hw_v : w_v.below F = v} {x : (New.LocField v)ˣ}

lemma factLFib_zk_L_mem_iff (S : TwistedTraceSetup Q p σ w_v hw_v x) (g : (baseChangeQuat Q.D L).QuatAdelic) :
    g ∈ (baseChangeQuat Q.D L).scalarAdelic.range ⊔ S.K_L ↔
      ∀ w : New.FinPlace L, Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g) ∈ locCenter w ⊔ S.K_L_loc w := by
  let D_L := baseChangeQuat Q.D L; let pL (w : New.FinPlace L) : D_L.QuatAdelic →* GL (Fin 2) (New.LocField w) := (Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom).comp (D_L.evalAt w)
  refine ⟨fun hg w ↦ (sup_le (by rintro _ ⟨z, rfl⟩; rw [Subgroup.mem_comap, MonoidHom.comp_apply, charTrivAux_evalAt_scalarAdelic]; exact Subgroup.mem_sup_left ⟨New.ideleAt w z, rfl⟩)
    (fun k hk ↦ Subgroup.mem_sup_right (((mem_K_L_iff_and_isLocalLevelAt S).1 k).mp hk w)) : D_L.scalarAdelic.range ⊔ S.K_L ≤ Subgroup.comap (pL w) (locCenter w ⊔ S.K_L_loc w)) hg, fun hg ↦ ?_⟩
  classical
  have hfin := (restricted_prod_K_L S).1 g
  let z : (New.𝔸f L)ˣ := ∏ w ∈ hfin.toFinset, New.locIdele w (mem_locCenter_sup_iff.mp (hg w)).choose
  have hk_mem : (D_L.scalarAdelic z)⁻¹ * g ∈ S.K_L := ((mem_K_L_iff_and_isLocalLevelAt S).1 _).mpr fun w ↦ by
    change pL w ((D_L.scalarAdelic z)⁻¹ * g) ∈ S.K_L_loc w; rw [map_mul, map_inv]; dsimp only [pL, MonoidHom.comp_apply]; rw [charTrivAux_evalAt_scalarAdelic, New.ideleAt_prod_locIdele]
    split_ifs with hw
    · obtain ⟨k, hk, heq⟩ := (mem_locCenter_sup_iff.mp (hg w)).choose_spec
      exact (inv_mul_eq_iff_eq_mul.mpr heq) ▸ hk
    · simp only [map_one, inv_one, one_mul]; exact not_not.mp fun hn ↦ hw (hfin.mem_toFinset.mpr hn)
  exact (show g = D_L.scalarAdelic z * ((D_L.scalarAdelic z)⁻¹ * g) by group) ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨z, rfl⟩) (Subgroup.mem_sup_right hk_mem)

lemma factLFib_relIndex_restricted_prod (S : TwistedTraceSetup Q p σ w_v hw_v x) (A_F : Subgroup Q.D.QuatAdelic)
    (H_u T₀_u S_u : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (hA : ∀ a : Q.D.QuatAdelic, a ∈ A_F ↔ ∀ u, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a) ∈ H_u u) (hS_le : ∀ u, S_u u ≤ H_u u) (T₀_A S_A : Subgroup A_F)
    (hTA : ∀ a : A_F, a ∈ T₀_A ↔ ∀ u, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a.1) ∈ T₀_u u) (hSA : ∀ a : A_F, a ∈ S_A ↔ ∀ u, Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a.1) ∈ S_u u)
    (U : Finset (New.FinPlace F)) (h_eq : ∀ u ∉ U, T₀_u u = S_u u) : T₀_A.relIndex S_A = ∏ u ∈ U, (T₀_u u).relIndex (S_u u) := by
  classical
  let f : S_A ⧸ T₀_A.subgroupOf S_A → ∀ u : U, S_u u ⧸ (T₀_u u.1).subgroupOf (S_u u.1) :=
    Quotient.lift (fun a u ↦ QuotientGroup.mk ⟨Units.map (Q.φ u.1).toMonoidHom (Q.D.evalAt u.1 a.1.1), (hSA a.1).mp a.2 u.1⟩)
      fun a b hab ↦ funext fun u ↦ QuotientGroup.eq.mpr <| by
        have h1 : a⁻¹ * b ∈ T₀_A.subgroupOf S_A := QuotientGroup.leftRel_apply.mp hab
        have hT := (hTA (a.1⁻¹ * b.1)).mp h1 u.1; rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]; simpa only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using hT
  have hf_inj : Function.Injective f := fun q₁ q₂ hq ↦ Quotient.inductionOn₂ q₁ q₂ (fun a b h ↦ QuotientGroup.eq.mpr <| (hTA (a.1⁻¹ * b.1)).mpr fun u ↦ by
    by_cases hu : u ∈ U; · simpa only [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv] using QuotientGroup.eq.mp (congrFun h ⟨u, hu⟩)
    · rw [h_eq u hu]; exact (hSA (a.1⁻¹ * b.1)).mp (S_A.mul_mem (S_A.inv_mem a.2) b.2) u) hq
  have hf_surj : Function.Surjective f := fun y ↦ by
    let g_loc : ∀ u : New.FinPlace F, GL (Fin 2) (New.LocField u) := fun u ↦ if hu : u ∈ U then (y ⟨u, hu⟩).out.1 else 1
    obtain ⟨a, ha⟩ := (restricted_prod_K'_F S).2 g_loc (U.finite_toSet.subset fun u hu ↦ by_contra fun hnu ↦ hu (by have hnu' : u ∉ U := hnu; simp [g_loc, hnu', one_mem]))
    have haA : a ∈ A_F := (hA a).mpr fun u ↦ by rw [ha u]; dsimp only [g_loc]; split_ifs with hu; exact hS_le u (y ⟨u, hu⟩).out.2; exact one_mem _
    have haS : (⟨a, haA⟩ : A_F) ∈ S_A := (hSA ⟨a, haA⟩).mpr fun u ↦ by rw [ha u]; dsimp only [g_loc]; split_ifs with hu; exact (y ⟨u, hu⟩).out.2; exact one_mem _
    refine ⟨QuotientGroup.mk ⟨⟨a, haA⟩, haS⟩, funext fun u ↦ ?_⟩
    have heq : (⟨Units.map (Q.φ u.1).toMonoidHom (Q.D.evalAt u.1 a), (hSA ⟨a, haA⟩).mp haS u.1⟩ : S_u u.1) = (y u).out := Subtype.ext (by dsimp only; rw [ha u.1]; simp [g_loc, u.2])
    change QuotientGroup.mk _ = y u; rw [heq, QuotientGroup.out_eq']
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_congr (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩), Nat.card_pi]; exact Finset.prod_coe_sort U fun u ↦ Nat.card (S_u u ⧸ (T₀_u u).subgroupOf (S_u u))

abbrev LOrb_IsSplit {F L : Type} [Field F] [Field L] [Algebra F L] (u : New.FinPlace F) : Prop := ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u
abbrev LOrb_pF (Q : QuatOrdinaryData ℓ F k O' ι v) (u : New.FinPlace F) (a : Q.D.QuatAdelic) := Units.map (Q.φ u).toMonoidHom (Q.D.evalAt u a)
abbrev LOrb_pL (Q : QuatOrdinaryData ℓ F k O' ι v) (w : New.FinPlace L) (g : (baseChangeQuat Q.D L).QuatAdelic) :=
  Units.map (baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))).toMonoidHom ((baseChangeQuat Q.D L).evalAt w g)

/-- Bundled hypotheses for `factL_globalTwistedOrbitalSum_eq_vol_mul_finprod_L`. -/
structure LOrbData (Q : QuatOrdinaryData ℓ F k O' ι v) (p : ℕ) (σ : L ≃ₐ[F] L)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (x : (New.LocField v)ˣ) where
  hp : p.Prime
  hgal : IsGalois F L
  hdeg : Module.finrank F L = p
  hσ_ord : orderOf σ = p
  hS_split : ∀ u ∈ Q.S, u ≠ v → (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧ LOrb_IsSplit (L := L) u
  hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v
  S : TwistedTraceSetup Q p σ w_v hw_v x
  s_L : Finset (New.FinPlace L)
  g_L : ∀ w : New.FinPlace L, GL (Fin 2) (New.LocField w)
  hsupp : ∀ w, w ∉ s_L → g_L w = 1
  hscal : ∀ (w : New.FinPlace L) (z : (New.LocField w)ˣ), let Kw : Set (GL (Fin 2) (New.LocField w)) := S.K_L_loc w
    Matrix.GeneralLinearGroup.scalar (Fin 2) z * g_L w ∈ Kw * {g_L w} * Kw → Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ S.K_L_loc w
  γ : Q.D.Carrierˣ
  hreg : (2 * γ.val.re) ^ 2 ≠ 4 * quatNrd γ.val
  δ : (baseChangeQuat Q.D L).Carrierˣ
  hnorm : globalTwistedNorm Q.D σ p δ = Units.map (quatMap (algebraMap F L)).toMonoidHom γ
  f_loc : New.FinPlace F → ℂ
  h_nonsplit : ∀ (u : New.FinPlace F) (w : New.FinPlace L) (hw : w.below F = u) (hw_fix : New.FinPlace.comap σ.toRingHom w = w),
    let σ_loc := New.locMap σ.toRingHom hw_fix; let δ_w := LOrb_pL Q w ((baseChangeQuat Q.D L).diagEmb δ)
    f_loc u = localTwistedOrbitalSum σ_loc (locTwistedCentralizer σ_loc δ_w) (locTwistedCompactModCenter σ_loc δ_w) (S.K_L_loc w)
      (localDoubleCosetTestFn ((Q.ω.comp (New.locIdele u)).comp (localNormAt hw)) (S.K_L_loc w) (g_L w)) δ_w
  w₀ : ∀ u : New.FinPlace F, LOrb_IsSplit (L := L) u → New.FinPlace L
  hw_i : ∀ u h (i : Fin p), ((New.FinPlace.comap σ.toRingHom)^[i.1] (w₀ u h)).below F = u
  e : ∀ u h (i : Fin p), New.LocField u ≃+* New.LocField ((New.FinPlace.comap σ.toRingHom)^[i.1] (w₀ u h))
  he : ∀ u h i z, e u h i z = New.locMap (algebraMap F L) (hw_i u h i) z
  hf_sp : ∀ u h,
    let δ_u : Fin p → GL (Fin 2) (New.LocField u) := fun i ↦
      Matrix.GeneralLinearGroup.map (e u h i).symm.toRingHom (LOrb_pL Q ((New.FinPlace.comap σ.toRingHom)^[i.1] (w₀ u h)) ((baseChangeQuat Q.D L).diagEmb δ))
    f_loc u = splitTwistedOrbitalSum hp.pos (splitTwistedCentralizer hp.pos δ_u) (splitTwistedCompactModCenter hp.pos δ_u) (Subgroup.pi Set.univ fun _ : Fin p ↦ S.K'_F_loc u)
      (fun g ↦ ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (S.K'_F_loc u) (Matrix.GeneralLinearGroup.map (e u h i).symm.toRingHom (g_L ((New.FinPlace.comap σ.toRingHom)^[i.1] (w₀ u h)))) (g i)) δ_u

abbrev LOrb_ω_L (_C : LOrbData Q p σ w_v hw_v x) := Q.ω.comp (Units.map (New.adeleNorm F L))
abbrev LOrb_ZK (C : LOrbData Q p σ w_v hw_v x) := (baseChangeQuat Q.D L).scalarAdelic.range ⊔ C.S.K_L
abbrev LOrb_bc (Q : QuatOrdinaryData ℓ F k O' ι v) (L : Type) [Field L] [NumberField L] [Algebra F L] := baseChangeAdelic Q.D L
abbrev LOrb_A_F (C : LOrbData Q p σ w_v hw_v x) := quatTwistedCentAdelic Q.D (MonoidHom.id _) C.γ
abbrev LOrb_A_L (C : LOrbData Q p σ w_v hw_v x) := quatTwistedCentAdelic (baseChangeQuat Q.D L) (galoisAdelic Q.D σ).toMonoidHom C.δ
abbrev LOrb_H_F (C : LOrbData Q p σ w_v hw_v x) := (globalTwistedCent Q.D (MonoidHom.id _) C.γ).map Q.D.diagEmb
abbrev LOrb_Z_F (_C : LOrbData Q p σ w_v hw_v x) := (quatCenterSubgroup Q.D).map Q.D.diagEmb
abbrev LOrb_T₀_F (C : LOrbData Q p σ w_v hw_v x) := quatGlobalRefSubgroupF Q.D Q.φ C.γ
abbrev LOrb_T₀_L (C : LOrbData Q p σ w_v hw_v x) := (LOrb_T₀_F C).map (LOrb_bc Q L)
abbrev LOrb_H_δ (C : LOrbData Q p σ w_v hw_v x) := (globalTwistedCent (baseChangeQuat Q.D L) (galoisCarrier Q.D σ) C.δ).map (baseChangeQuat Q.D L).diagEmb
abbrev LOrb_Z_δ (C : LOrbData Q p σ w_v hw_v x) := (globalTwistedCent (baseChangeQuat Q.D L) (galoisCarrier Q.D σ) C.δ ⊓ quatCenterSubgroup (baseChangeQuat Q.D L)).map (baseChangeQuat Q.D L).diagEmb
abbrev LOrb_γ_u (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) := LOrb_pF Q u (Q.D.diagEmb C.γ)
abbrev LOrb_δ_w (C : LOrbData Q p σ w_v hw_v x) (w : New.FinPlace L) := LOrb_pL Q w ((baseChangeQuat Q.D L).diagEmb C.δ)
abbrev LOrb_w_of (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (i : Fin p) := (New.FinPlace.comap σ.toRingHom)^[i.1] (C.w₀ u h)
abbrev LOrb_mL_of (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (i : Fin p) : GL (Fin 2) (New.LocField (LOrb_w_of C u h i)) →* GL (Fin 2) (New.LocField u) := Matrix.GeneralLinearGroup.map (n := Fin 2) (C.e u h i).symm.toRingHom
abbrev LOrb_δ_u_of (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (i : Fin p) := LOrb_mL_of C u h i (LOrb_δ_w C (LOrb_w_of C u h i))
abbrev LOrb_ZK_sp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) : Subgroup (Fin p → GL (Fin 2) (New.LocField u)) := Subgroup.pi Set.univ (fun _ : Fin p ↦ locCenter u) ⊔ Subgroup.pi Set.univ (fun _ : Fin p ↦ C.S.K'_F_loc u)
def LOrb_w_ns (_C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hnu : ¬ LOrb_IsSplit (L := L) u) := (factLFib_nonsplit_unique_place σ hnu).choose
lemma LOrb_hw_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hnu : ¬ LOrb_IsSplit (L := L) u) : (LOrb_w_ns C u hnu).below F = u := (factLFib_nonsplit_unique_place σ hnu).choose_spec.1
lemma LOrb_huniq_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hnu : ¬ LOrb_IsSplit (L := L) u) : ∀ w : New.FinPlace L, w.below F = u → w = LOrb_w_ns C u hnu := (factLFib_nonsplit_unique_place σ hnu).choose_spec.2.1
lemma LOrb_hw_fix_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hnu : ¬ LOrb_IsSplit (L := L) u) : New.FinPlace.comap σ.toRingHom (LOrb_w_ns C u hnu) = LOrb_w_ns C u hnu := (factLFib_nonsplit_unique_place σ hnu).choose_spec.2.2
abbrev LOrb_σ_loc_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hnu : ¬ LOrb_IsSplit (L := L) u) := New.locMap σ.toRingHom (LOrb_hw_fix_ns C u hnu)
abbrev LOrb_H_sp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) := splitTwistedCentralizer C.hp.pos (LOrb_δ_u_of C u h)
abbrev LOrb_H_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) := locTwistedCentralizer (LOrb_σ_loc_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h))
abbrev LOrb_ZK_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) := locCenter (LOrb_w_ns C u h) ⊔ C.S.K_L_loc (LOrb_w_ns C u h)
abbrev LOrb_g_sp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (g : (baseChangeQuat Q.D L).QuatAdelic) (i : Fin p) := LOrb_mL_of C u h i (LOrb_pL Q (LOrb_w_of C u h i) g)
abbrev LOrb_Q_sp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) : Type := DoubleCoset.Quotient (LOrb_H_sp C u h : Set (Fin p → GL (Fin 2) (New.LocField u))) (LOrb_ZK_sp C u : Set _)
abbrev LOrb_Q_ns (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) : Type := DoubleCoset.Quotient (LOrb_H_ns C u h : Set (GL (Fin 2) (New.LocField (LOrb_w_ns C u h)))) (LOrb_ZK_ns C u h : Set _)

/-- Cast-free local double-coset fiber at a finite place `u` of `F`. -/
structure LOrbFib (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) where
  sp : ∀ h : LOrb_IsSplit (L := L) u, LOrb_Q_sp C u h
  ns : ∀ h : ¬ LOrb_IsSplit (L := L) u, LOrb_Q_ns C u h

namespace LOrbFib
open Classical
lemma ext_sp {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : LOrb_IsSplit (L := L) u) {q₁ q₂ : LOrbFib C u} (hq : q₁.sp h = q₂.sp h) : q₁ = q₂ := by
  cases q₁; cases q₂; congr 1; exact funext fun _ ↦ hq; exact funext fun hns ↦ absurd h hns
lemma ext_ns {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : ¬ LOrb_IsSplit (L := L) u) {q₁ q₂ : LOrbFib C u} (hq : q₁.ns h = q₂.ns h) : q₁ = q₂ := by
  cases q₁; cases q₂; congr 1; exact funext fun hsp ↦ absurd hsp h; exact funext fun _ ↦ hq
def equivSp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) : LOrb_Q_sp C u h ≃ LOrbFib C u :=
  ⟨fun q ↦ ⟨fun _ ↦ q, fun hns ↦ absurd h hns⟩, fun q ↦ q.sp h, fun _ ↦ rfl, fun _ ↦ ext_sp h rfl⟩
def equivNs (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) : LOrb_Q_ns C u h ≃ LOrbFib C u :=
  ⟨fun q ↦ ⟨fun hsp ↦ absurd hsp h, fun _ ↦ q⟩, fun q ↦ q.ns h, fun _ ↦ rfl, fun _ ↦ ext_ns h rfl⟩
def base (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) : LOrbFib C u :=
  ⟨fun h ↦ DoubleCoset.mk (LOrb_H_sp C u h) (LOrb_ZK_sp C u) 1, fun h ↦ DoubleCoset.mk (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) 1⟩
def mkOf (C : LOrbData Q p σ w_v hw_v x) (g : (baseChangeQuat Q.D L).QuatAdelic) (u : New.FinPlace F) : LOrbFib C u :=
  ⟨fun h ↦ DoubleCoset.mk (LOrb_H_sp C u h) (LOrb_ZK_sp C u) (LOrb_g_sp C u h g), fun h ↦ DoubleCoset.mk (LOrb_H_ns C u h) (LOrb_ZK_ns C u h) (LOrb_pL Q (LOrb_w_ns C u h) g)⟩
def wSp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (q : LOrb_Q_sp C u h) : ℂ :=
  let T₀ := splitTwistedCompactModCenter C.hp.pos (LOrb_δ_u_of C u h); let S_q := LOrb_H_sp C u h ⊓ (ConjAct.toConjAct q.out • LOrb_ZK_sp C u)
  ((T₀.relIndex S_q : ℂ)⁻¹ * (S_q.relIndex T₀ : ℂ))
def wNs (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) (q : LOrb_Q_ns C u h) : ℂ :=
  let T₀ := locTwistedCompactModCenter (LOrb_σ_loc_ns C u h) (LOrb_δ_w C (LOrb_w_ns C u h)); let S_q := LOrb_H_ns C u h ⊓ (ConjAct.toConjAct q.out • LOrb_ZK_ns C u h)
  ((T₀.relIndex S_q : ℂ)⁻¹ * (S_q.relIndex T₀ : ℂ))
def w (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (q : LOrbFib C u) : ℂ := if h : LOrb_IsSplit (L := L) u then wSp C u h (q.sp h) else wNs C u h (q.ns h)
lemma w_eq_sp {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : LOrb_IsSplit (L := L) u) (q : LOrbFib C u) : w C u q = wSp C u h (q.sp h) := dite_eq_left h
lemma w_eq_ns {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : ¬ LOrb_IsSplit (L := L) u) (q : LOrbFib C u) : w C u q = wNs C u h (q.ns h) := dite_eq_right h
def tSp (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : LOrb_IsSplit (L := L) u) (q : LOrb_Q_sp C u h) : ℂ :=
  ∏ i : Fin p, localDoubleCosetTestFn (Q.ω.comp (New.locIdele u)) (C.S.K'_F_loc u) (LOrb_mL_of C u h i (C.g_L (LOrb_w_of C u h i))) ((q.out⁻¹ * LOrb_δ_u_of C u h * splitShift C.hp.pos q.out) i)
def tNs (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (h : ¬ LOrb_IsSplit (L := L) u) (q : LOrb_Q_ns C u h) : ℂ :=
  localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele (LOrb_w_ns C u h))) (C.S.K_L_loc (LOrb_w_ns C u h)) (C.g_L (LOrb_w_ns C u h)) (q.out⁻¹ * LOrb_δ_w C (LOrb_w_ns C u h) * Matrix.GeneralLinearGroup.map (LOrb_σ_loc_ns C u h) q.out)
def t (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (q : LOrbFib C u) : ℂ := if h : LOrb_IsSplit (L := L) u then tSp C u h (q.sp h) else tNs C u h (q.ns h)
lemma t_eq_sp {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : LOrb_IsSplit (L := L) u) (q : LOrbFib C u) : t C u q = tSp C u h (q.sp h) := dite_eq_left h
lemma t_eq_ns {C : LOrbData Q p σ w_v hw_v x} {u : New.FinPlace F} (h : ¬ LOrb_IsSplit (L := L) u) (q : LOrbFib C u) : t C u q = tNs C u h (q.ns h) := dite_eq_right h
end LOrbFib

lemma factLFib_hω_triv (C : LOrbData Q p σ w_v hw_v x) (w : New.FinPlace L) (z : (New.LocField w)ˣ)
    (hz : Matrix.GeneralLinearGroup.scalar (Fin 2) z ∈ C.S.K_L_loc w) : LOrb_ω_L C (New.locIdele w z) = 1 :=
  letI := C.hgal; omega_L_triv_on_K_L C.S C.hp C.hdeg C.hσ_ord C.hS_split (New.locIdele w z) <| by
    rw [← quatLocEmb_scalar (D := baseChangeQuat Q.D L) (u := w) (φ_u := baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))) z]; exact ((mem_K_L_iff_and_isLocalLevelAt C.S).2 w).1 _ hz

lemma factLFib_htest_one (C : LOrbData Q p σ w_v hw_v x) (w : New.FinPlace L) (hgw : C.g_L w = 1) {g : GL (Fin 2) (New.LocField w)} (hg : g ∈ C.S.K_L_loc w) :
    localDoubleCosetTestFn ((LOrb_ω_L C).comp (New.locIdele w)) (C.S.K_L_loc w) (C.g_L w) g = 1 := by
  simpa using localDoubleCosetTestFn_eq_of_mem ((LOrb_ω_L C).comp (New.locIdele w)) (C.S.K_L_loc w) (C.g_L w)
    (fun s _ hy hsy ↦ factLFib_hω_triv C w s (C.hscal w s (testFnAux_doubleCoset_scalar_shift hy hsy))) (z := 1) (g := g) (testFnAux_mem_doubleCoset.mpr ⟨g, hg, 1, one_mem _, by simp [hgw]⟩)

lemma factLFib_hreg_u (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) : (LOrb_γ_u C u).val.trace ^ 2 ≠ 4 * (LOrb_γ_u C u).val.det := fun heq ↦ by
  have htd := volumeAux_trace_det_quatMap (Q.φ u) C.γ.val
  change (LOrb_γ_u C u).val.trace = algebraMap F (New.LocField u) (2 * C.γ.val.re) ∧ (LOrb_γ_u C u).val.det = algebraMap F (New.LocField u) (Q.D.nrd C.γ.val) at htd
  exact C.hreg ((algebraMap F (New.LocField u)).injective (by simpa only [map_pow, map_mul, map_ofNat, ← htd.1, ← htd.2] using heq))

lemma factLFib_hmL_locMap (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hu : LOrb_IsSplit (L := L) u) (i : Fin p) (M : GL (Fin 2) (New.LocField u)) :
    LOrb_mL_of C u hu i (Matrix.GeneralLinearGroup.map (New.locMap (algebraMap F L) (C.hw_i u hu i)) M) = M :=
  Units.ext <| Matrix.ext fun r c ↦ by change (C.e u hu i).symm (New.locMap (algebraMap F L) (C.hw_i u hu i) (M.val r c)) = _; rw [← C.he u hu i (M.val r c), (C.e u hu i).symm_apply_apply]

lemma factLFib_hmL_inv (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hu : LOrb_IsSplit (L := L) u) (i : Fin p) (g : GL (Fin 2) (New.LocField (LOrb_w_of C u hu i))) :
    Matrix.GeneralLinearGroup.map (C.e u hu i).toRingHom (LOrb_mL_of C u hu i g) = g :=
  Units.ext <| Matrix.ext fun r c ↦ (C.e u hu i).apply_symm_apply (g.val r c)

lemma factLFib_hmL_K_iff (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hu : LOrb_IsSplit (L := L) u) (i : Fin p) (g : GL (Fin 2) (New.LocField (LOrb_w_of C u hu i))) :
    LOrb_mL_of C u hu i g ∈ C.S.K'_F_loc u ↔ g ∈ C.S.K_L_loc (LOrb_w_of C u hu i) := by
  have htfn := letI := C.hgal; factLAux_testFn_props C.hp C.hdeg C.hσ_ord C.hS_split C.hw_v_uniq C.S C.g_L C.hscal
  rw [(htfn.2 u hu (C.w₀ u hu) (C.hw_i u hu) (C.e u hu) (C.he u hu)).1 i, factLFib_hmL_inv C u hu i g]

lemma factLFib_hmL_ZK_iff (C : LOrbData Q p σ w_v hw_v x) (u : New.FinPlace F) (hu : LOrb_IsSplit (L := L) u) (i : Fin p) (g : GL (Fin 2) (New.LocField (LOrb_w_of C u hu i))) :
    LOrb_mL_of C u hu i g ∈ locCenter u ⊔ C.S.K'_F_loc u ↔ g ∈ locCenter (LOrb_w_of C u hu i) ⊔ C.S.K_L_loc (LOrb_w_of C u hu i) := by
  have htfn := letI := C.hgal; factLAux_testFn_props C.hp C.hdeg C.hσ_ord C.hS_split C.hw_v_uniq C.S C.g_L C.hscal
  constructor
  · intro hg; obtain ⟨z, k, hk, hgk⟩ := mem_locCenter_sup_iff.mp hg; have h1 := congrArg (Matrix.GeneralLinearGroup.map (C.e u hu i).toRingHom) hgk
    rw [factLFib_hmL_inv C u hu i g, map_mul, factLFib_gl_map_scalar] at h1; rw [h1]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ((htfn.2 u hu (C.w₀ u hu) (C.hw_i u hu) (C.e u hu) (C.he u hu)).1 i k |>.mp hk))
  · intro hg; obtain ⟨z, k, hk, hgk⟩ := mem_locCenter_sup_iff.mp hg; rw [hgk, map_mul, factLFib_gl_map_scalar]
    exact mul_mem (Subgroup.mem_sup_left ⟨_, rfl⟩) (Subgroup.mem_sup_right ((factLFib_hmL_K_iff C u hu i k).mpr hk))

def factLFib_e_A (C : LOrbData Q p σ w_v hw_v x) : LOrb_A_F C ≃* LOrb_A_L C :=
  let hiso := letI := C.hgal; centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def C.hp C.hdeg σ C.hσ_ord C.γ C.hreg C.δ C.hnorm
  let mem_AL (y) : y ∈ LOrb_A_L C ↔ y ∈ (LOrb_A_F C).map (LOrb_bc Q L) := by dsimp only [LOrb_A_L, LOrb_A_F, LOrb_bc]; rw [← hiso.2.2.1]
  ⟨⟨fun a ↦ ⟨LOrb_bc Q L a.1, (mem_AL _).mpr ⟨a.1, a.2, rfl⟩⟩, fun b ↦ ⟨((mem_AL b.1).mp b.2).choose, ((mem_AL b.1).mp b.2).choose_spec.1⟩,
    fun a ↦ Subtype.ext (hiso.2.1 ((mem_AL _).mp ((mem_AL _).mpr ⟨a.1, a.2, rfl⟩)).choose_spec.2), fun b ↦ Subtype.ext ((mem_AL b.1).mp b.2).choose_spec.2⟩,
    fun _ _ ↦ Subtype.ext (map_mul (LOrb_bc Q L) _ _)⟩

lemma factLFib_sub_map (C : LOrbData Q p σ w_v hw_v x) (K : Subgroup Q.D.QuatAdelic) :
    (K.map (LOrb_bc Q L)).subgroupOf (LOrb_A_L C) = (K.subgroupOf (LOrb_A_F C)).map (factLFib_e_A C).toMonoidHom := by
  have hiso := letI := C.hgal; centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def C.hp C.hdeg σ C.hσ_ord C.γ C.hreg C.δ C.hnorm
  ext ⟨y, hy⟩; simp only [Subgroup.mem_subgroupOf, Subgroup.mem_map, Subtype.exists]
  exact ⟨fun ⟨a, ha, he⟩ ↦ by
      subst he; have hmem : LOrb_bc Q L a ∈ (LOrb_A_F C).map (LOrb_bc Q L) := by dsimp only [LOrb_A_L, LOrb_A_F, LOrb_bc] at hy ⊢; rw [hiso.2.2.1]; exact hy
      exact ⟨a, hiso.2.1 hmem.choose_spec.2 ▸ hmem.choose_spec.1, ha, rfl⟩,
    fun ⟨a, _, ha, heq⟩ ↦ ⟨a, ha, congrArg Subtype.val heq⟩⟩

lemma factLFib_coset_prep (C : LOrbData Q p σ w_v hw_v x) :
    LOrb_H_δ C ≤ LOrb_A_L C ∧ LOrb_Z_δ C ≤ LOrb_H_δ C ⊓ LOrb_T₀_L C ∧
    (∀ g : (baseChangeQuat Q.D L).QuatAdelic, LOrb_Z_δ C ≤ ConjAct.toConjAct g • LOrb_ZK C) ∧ (∀ a ∈ LOrb_A_L C, ∀ b ∈ LOrb_A_L C, a * b = b * a) ∧
    Nonempty (DoubleCoset.Quotient ((LOrb_H_F C).subgroupOf (LOrb_A_F C) : Set (LOrb_A_F C)) ((LOrb_T₀_F C).subgroupOf (LOrb_A_F C) : Set (LOrb_A_F C)) ≃
      DoubleCoset.Quotient ((LOrb_H_δ C).subgroupOf (LOrb_A_L C) : Set (LOrb_A_L C)) ((LOrb_T₀_L C).subgroupOf (LOrb_A_L C) : Set (LOrb_A_L C))) ∧
    ((LOrb_Z_δ C).subgroupOf (LOrb_A_L C)).relIndex ((LOrb_H_δ C).subgroupOf (LOrb_A_L C) ⊓ (LOrb_T₀_L C).subgroupOf (LOrb_A_L C)) =
      ((LOrb_Z_F C).subgroupOf (LOrb_A_F C)).relIndex ((LOrb_H_F C).subgroupOf (LOrb_A_F C) ⊓ (LOrb_T₀_F C).subgroupOf (LOrb_A_F C)) := by
  obtain ⟨hA_comm, _, hA_map, hH_map, hZ_map⟩ := letI := C.hgal; centralizer_adelic_comm_and_baseChange_iso Q.D Q.D_def C.hp C.hdeg σ C.hσ_ord C.γ C.hreg C.δ C.hnorm
  have hHF : LOrb_H_F C ≤ LOrb_A_F C := by rintro _ ⟨h, hh, rfl⟩; change (Q.D.diagEmb h)⁻¹ * Q.D.diagEmb C.γ * Q.D.diagEmb h = Q.D.diagEmb C.γ; rw [← map_inv, ← map_mul, ← map_mul]; exact congrArg Q.D.diagEmb hh
  have hZF_H : LOrb_Z_F C ≤ LOrb_H_F C := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; refine ⟨Units.map (algebraMap F Q.D.Carrier).toMonoidHom a, ?_, rfl⟩
    have hc : Units.map (algebraMap F Q.D.Carrier).toMonoidHom a * C.γ = C.γ * Units.map (algebraMap F Q.D.Carrier).toMonoidHom a := Units.ext (QuaternionAlgebra.coe_commutes a.val C.γ.val)
    change (Units.map (algebraMap F Q.D.Carrier).toMonoidHom a)⁻¹ * C.γ * Units.map (algebraMap F Q.D.Carrier).toMonoidHom a = C.γ; rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
  have hZF_T : LOrb_Z_F C ≤ LOrb_T₀_F C := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩; refine ⟨hHF (hZF_H ⟨_, ⟨a, rfl⟩, rfl⟩), fun u ↦ ?_⟩; rw [factLFib_diagEmb_eq_scalarAdelic Q.D a, charTrivAux_evalAt_scalarAdelic]
    exact Subgroup.mem_sup_left ⟨⟨New.ideleAt u (New.principalIdele a), rfl⟩, by change (Matrix.GeneralLinearGroup.scalar (Fin 2) _)⁻¹ * LOrb_γ_u C u * _ = LOrb_γ_u C u; rw [← map_inv, Matrix.GeneralLinearGroup.scalar_commute, mul_assoc, map_inv, inv_mul_cancel, mul_one]⟩
  have hH : LOrb_H_δ C ≤ LOrb_A_L C := by dsimp only [LOrb_H_δ, LOrb_A_L]; rw [← hH_map, ← hA_map]; exact Subgroup.map_mono hHF
  have hZ : LOrb_Z_δ C ≤ LOrb_H_δ C ⊓ LOrb_T₀_L C := by dsimp only [LOrb_Z_δ, LOrb_H_δ, LOrb_T₀_L, LOrb_bc]; rw [← hZ_map, ← hH_map]; exact le_inf (Subgroup.map_mono hZF_H) (Subgroup.map_mono hZF_T)
  have hZ_ZK (g : (baseChangeQuat Q.D L).QuatAdelic) : LOrb_Z_δ C ≤ ConjAct.toConjAct g • LOrb_ZK C := fun t ht ↦ by
    rcases (Subgroup.map_mono inf_le_right ht : t ∈ (quatCenterSubgroup (baseChangeQuat Q.D L)).map _) with ⟨_, ⟨a, rfl⟩, rfl⟩
    have hc : (baseChangeQuat Q.D L).scalarAdelic (New.principalIdele a) * g = g * (baseChangeQuat Q.D L).scalarAdelic (New.principalIdele a) := Units.ext (QuaternionAlgebra.coe_commutes (New.principalIdele a).val g.val)
    rw [factLFib_mem_conj_smul_iff, factLFib_diagEmb_eq_scalarAdelic _ a, mul_assoc, hc, ← mul_assoc, inv_mul_cancel, one_mul]; exact Subgroup.mem_sup_left ⟨New.principalIdele a, rfl⟩
  have hcomm : ∀ a ∈ LOrb_A_L C, ∀ b ∈ LOrb_A_L C, a * b = b * a := fun a ha b hb ↦ by
    dsimp only [LOrb_A_L] at ha hb; rw [← hA_map] at ha hb; rcases ha with ⟨a', ha', rfl⟩; rcases hb with ⟨b', hb', rfl⟩; rw [← map_mul, ← map_mul, hA_comm a' ha' b' hb']
  have hH_sub : (LOrb_H_δ C).subgroupOf (LOrb_A_L C) = ((LOrb_H_F C).subgroupOf (LOrb_A_F C)).map (factLFib_e_A C).toMonoidHom := by dsimp only [LOrb_H_δ]; rw [← hH_map]; exact factLFib_sub_map C (LOrb_H_F C)
  have hZ_sub : (LOrb_Z_δ C).subgroupOf (LOrb_A_L C) = ((LOrb_Z_F C).subgroupOf (LOrb_A_F C)).map (factLFib_e_A C).toMonoidHom := by dsimp only [LOrb_Z_δ]; rw [← hZ_map]; exact factLFib_sub_map C (LOrb_Z_F C)
  have hT_sub : (LOrb_T₀_L C).subgroupOf (LOrb_A_L C) = ((LOrb_T₀_F C).subgroupOf (LOrb_A_F C)).map (factLFib_e_A C).toMonoidHom := factLFib_sub_map C (LOrb_T₀_F C)
  exact ⟨hH, hZ, hZ_ZK, hcomm, ⟨by rw [hH_sub, hT_sub]; exact factLFib_doubleCoset_equiv_of_mulEquiv (factLFib_e_A C) _ _⟩,
    by rw [hZ_sub, hH_sub, hT_sub]; exact factLFib_relIndex_inf_map_of_mulEquiv (factLFib_e_A C) _ _ _⟩

lemma factLFib_hΔ_fin (C : LOrbData Q p σ w_v hw_v x) :
    {u : New.FinPlace F | Valued.v ((LOrb_γ_u C u).val.trace ^ 2 - 4 * (LOrb_γ_u C u).val.det) ≠ 1}.Finite := by
  let Δ_F : F := (2 * C.γ.val.re) ^ 2 - 4 * quatNrd C.γ.val; have hΔ_ne : Δ_F ≠ 0 := sub_ne_zero.mpr C.hreg
  refine (Filter.eventually_cofinite.mp ((algebraMap F (New.𝔸f F) Δ_F).2.and (algebraMap F (New.𝔸f F) Δ_F⁻¹).2)).subset fun u hu ↦ by_contra fun hn ↦ ?_
  simp only [Set.mem_ofPred_eq, not_not] at hn hu; have htd := volumeAux_trace_det_quatMap (Q.φ u) C.γ.val
  have heq : (LOrb_γ_u C u).val.trace ^ 2 - 4 * (LOrb_γ_u C u).val.det = algebraMap F (New.LocField u) Δ_F := by
    change (Q.φ u (quatMap (algebraMap F (New.LocField u)) C.γ.val)).trace ^ 2 - 4 * (Q.φ u (quatMap (algebraMap F (New.LocField u)) C.γ.val)).det = _; rw [htd.1, htd.2]; simp only [Δ_F, QuatAlg.nrd, map_sub, map_pow, map_mul, map_ofNat]
  have hv1 : Valued.v (algebraMap F (New.LocField u) Δ_F) ≤ 1 := New.mem_LocInt.mp hn.1
  have hv2 : (Valued.v (algebraMap F (New.LocField u) Δ_F))⁻¹ ≤ 1 := by rw [← map_inv₀, ← map_inv₀]; exact New.mem_LocInt.mp hn.2
  rw [inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.zero_iff Valued.v).not.mpr ((map_ne_zero_iff _ (algebraMap F (New.LocField u)).injective).mpr hΔ_ne)))] at hv2
  exact hu (heq ▸ le_antisymm hv1 hv2)

open Classical in
def factLFib_U₀ (C : LOrbData Q p σ w_v hw_v x) : Finset (New.FinPlace F) :=
  Q.S ∪ C.S.Ram_aux.toFinset ∪ C.s_L.image (fun w ↦ w.below F) ∪ ((restricted_prod_K'_F C.S).1 (Q.D.diagEmb C.γ)).toFinset ∪
    (((restricted_prod_K_L C.S).1 ((baseChangeQuat Q.D L).diagEmb C.δ)).toFinset.image (fun w ↦ w.below F)) ∪ (factLFib_hΔ_fin C).toFinset

lemma factLFib_hU₀_disc (C : LOrbData Q p σ w_v hw_v x) {u : New.FinPlace F} (hu : u ∉ factLFib_U₀ C) :
    u ∉ Q.S ∧ u ∉ C.S.Ram_aux ∧ (∀ w, w.below F = u → w ∉ C.s_L) ∧ LOrb_γ_u C u ∈ locMaxCompact u ∧
    (∀ w, w.below F = u → LOrb_δ_w C w ∈ locMaxCompact w) ∧ Valued.v ((LOrb_γ_u C u).val.trace ^ 2 - 4 * (LOrb_γ_u C u).val.det) = 1 := by
  classical
  simp only [factLFib_U₀, Finset.mem_union, Finset.mem_image, List.mem_toFinset, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or, not_not] at hu
  have hun := C.S.unram_off_SL u hu.1.1.1.1.1 hu.1.1.1.1.2
  exact ⟨hu.1.1.1.1.1, hu.1.1.1.1.2, fun w hw hws ↦ hu.1.1.1.2 ⟨w, hws, hw⟩, hun.1 ▸ hu.1.1.2, fun w hw ↦ (hun.2.1 w hw).2 ▸ not_not.mp fun hn ↦ hu.1.2 ⟨w, hn, hw⟩, hu.2⟩

end OrbitalFactorizationLFiber
end Lib.HilbertGalois.BaseChange
