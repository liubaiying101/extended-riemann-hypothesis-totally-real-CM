module

public import Lib.HilbertGalois.BaseChange.BaseChangeDefs
public import Lib.HilbertGalois.BaseChange.BaseChangeLocalDefs
public import Lib.HilbertGalois.BaseChange.CyclicBaseChangeHelpers
public import Lib.HilbertGalois.BaseChange.QuatTwistedTrace
public import Lib.HilbertGalois.BaseChange.TotallyRealCyclicStep
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeCharPullback
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeElim
import Lib.HilbertGalois.BaseChange.CyclicBaseChangeGaloisOps
import Lib.HilbertGalois.BaseChange.QuatFiniteDim
import Lib.HilbertGalois.BaseChange.QuatHeckeGaloisOps
import Lib.HilbertGalois.BaseChange.QuatTraceExpansion
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo

/-!
# Prime-degree cyclic base change of `QuatOrdinaryData`

Re-exports `CyclicBaseChangeHelpers` and proves `exists_cyclic_baseChange_quatOrdinaryData` by
combining `QuatTwistedTrace.quat_twisted_trace_identity`,
`CyclicBaseChangeHelpers.exists_good_split_prime_trace_ne_zero`, the operator-level Hecke and
Galois properties (`QuatHeckeGaloisOps`, `CyclicBaseChangeGaloisOps`), the central-character
pullback (`CyclicBaseChangeCharPullback`), and the polynomial twisted-trace elimination
(`CyclicBaseChangeElim`).
-/

@[expose] public section

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField
  Lib.HilbertGalois Lib.BrumerStark
open scoped Quaternion Matrix nonZeroDivisors NumberField Lib.HilbertGalois

namespace Lib.HilbertGalois.BaseChange

section CyclicStep

private lemma evalAt_singleQuatUnit_same {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (v : New.FinPlace F) (u : (D.atFinPlace v)ˣ) :
    D.evalAt v (D.singleQuatUnit v u) = u := by
  apply Units.ext
  exact QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) v = _; simp)
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) v = _; simp)

private lemma evalAt_singleQuatUnit_ne {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) {v w : New.FinPlace F} (h : w ≠ v) (u : (D.atFinPlace v)ˣ) :
    D.evalAt w (D.singleQuatUnit v u) = 1 := by
  apply Units.ext
  exact QuaternionAlgebra.ext
    (by change (1 + New.singleAdele v ((u : D.atFinPlace v).re - 1)) w = 1; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (u : D.atFinPlace v).imI) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (u : D.atFinPlace v).imJ) w = 0; simp [New.singleAdele_of_ne h])
    (by change (New.singleAdele v (u : D.atFinPlace v).imK) w = 0; simp [New.singleAdele_of_ne h])

private lemma singleQuatUnit_evalAt_mem {F : Type} [Field F] [NumberField F]
    (D : QuatAlg F) (𝒪 : D.QuatOrder) (K : Subgroup D.QuatAdelic)
    (φ : ∀ u : New.FinPlace F, D.atFinPlace u ≃ₐ[New.LocField u] Matrix (Fin 2) (Fin 2) (New.LocField u))
    (K_loc : ∀ u : New.FinPlace F, Subgroup (GL (Fin 2) (New.LocField u)))
    (hprod : ∀ g : D.QuatAdelic, g ∈ K ↔ g ∈ D.adelicOrderUnits 𝒪 ∧
      ∀ u : New.FinPlace F, Units.map (φ u).toMonoidHom (D.evalAt u g) ∈ K_loc u)
    (u : New.FinPlace F) (g : D.QuatAdelic) (hg : g ∈ K) :
    D.singleQuatUnit u (D.evalAt u g) ∈ K := by
  obtain ⟨hg_ord, hg_loc⟩ := (hprod g).mp hg
  refine (hprod _).mpr ⟨fun u' ↦ ?_, fun u' ↦ ?_⟩
  · by_cases h : u' = u
    · subst h; rw [evalAt_singleQuatUnit_same, ← map_inv, evalAt_singleQuatUnit_same]; exact hg_ord u'
    · rw [evalAt_singleQuatUnit_ne D h, ← map_inv, evalAt_singleQuatUnit_ne D h]
      exact ⟨Subring.one_mem _, Subring.one_mem _⟩
  · by_cases h : u' = u
    · subst h; rw [evalAt_singleQuatUnit_same]; exact hg_loc u'
    · rw [evalAt_singleQuatUnit_ne D h, map_one]; exact Subgroup.one_mem _

private lemma comap_comp_eq_self {L : Type} [Field L] [NumberField L]
    (f g : L →+* L) (hfg : ∀ x, f (g x) = x) (w : New.FinPlace L) :
    New.FinPlace.comap g (New.FinPlace.comap f w) = w := by
  ext x
  have h : RingOfIntegers.mapRingHom f (RingOfIntegers.mapRingHom g x) = x := by
    ext; exact hfg x
  rw [New.FinPlace.mem_comap, New.FinPlace.mem_comap, h]

private lemma comap_below {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (σ : L ≃ₐ[F] L) (w : New.FinPlace L) :
    (New.FinPlace.comap σ.toRingHom w).below F = w.below F := by
  ext x
  change RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) x) ∈ w.asIdeal ↔
    RingOfIntegers.mapRingHom (algebraMap F L) x ∈ w.asIdeal
  have h : RingOfIntegers.mapRingHom σ.toRingHom (RingOfIntegers.mapRingHom (algebraMap F L) x) =
      RingOfIntegers.mapRingHom (algebraMap F L) x := by
    ext; exact σ.commutes x
  rw [h]

private lemma restrict_pow_coe {M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : Submodule ℂ M) (A : Module.End ℂ M) (hA : ∀ x ∈ p, A x ∈ p) (n : ℕ) (x : p) :
    (((A.restrict hA) ^ n) x : M) = (A ^ n) x.1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, LinearMap.coe_restrict_apply, ih]

private lemma restrict_list_prod_pow_coe {α M : Type*} [AddCommGroup M] [Module ℂ M]
    (p : Submodule ℂ M) (B : α → Module.End ℂ M) (hB : ∀ u, ∀ x ∈ p, B u x ∈ p)
    (e : α → ℕ) (L : List α) (x : p) :
    (((L.map fun u ↦ (B u).restrict (hB u) ^ e u).prod) x : M) =
      (L.map fun u ↦ B u ^ e u).prod x.1 := by
  induction L generalizing x with
  | nil => rfl
  | cons u L ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
      mul_apply_eq_comp, mul_apply_eq_comp, restrict_pow_coe, ih]

variable {F : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [Algebra F New.Ω]

/-- **Prime-degree totally real cyclic base change of `QuatOrdinaryData`**: transfers `Q` over `F`
to `Q_L` over `L` (`[L : F] = p`), preserving `α_v`, pulling back `ω` via `adeleNorm F L`, and
matching `a_T, a_S` at all split unramified places `w ∉ Q_L.S`. -/
theorem exists_cyclic_baseChange_quatOrdinaryData {ℓ : ℕ} [Fact ℓ.Prime] {k : ℕ} (hk3 : 3 ≤ k)
    {O' : Type} [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
    [Algebra ℤ_[ℓ] O'] [Module.Finite ℤ_[ℓ] O'] {ι : O' →+* ℂ} (hι : Function.Injective ι)
    {v : New.FinPlace F} (Q : QuatOrdinaryData ℓ F k O' ι v)
    {S_bad : Finset (New.FinPlace F)} (hS_le : Q.S ⊆ S_bad)
    {ρ : Gal(New.Ω/F) →* GL (Fin 2) O'} (hρ_cont : IsAdicContinuousRep ρ)
    (ha_T : ∀ u : New.FinPlace F, u ∉ S_bad → u.q.Prime → (ℓ : 𝓞 F) ∉ u.asIdeal →
      ∀ A : New.ClosurePlace, New.IsPlaceOver A u →
        ∀ τ : Gal(New.Ω/F), New.IsFrob A u.q τ →
          ι (Matrix.trace (ρ τ : Matrix (Fin 2) (Fin 2) O')) = Q.a_T u)
    {L : Type} [Field L] [NumberField L] [NumberField.IsTotallyReal L]
    [Algebra F L] [Algebra L New.Ω] [IsScalarTower F L New.Ω] [IsGalois F L]
    {p : ℕ} (hp : p.Prime) (hdeg : Module.finrank F L = p)
    (σ : L ≃ₐ[F] L) (hσ_ord : orderOf σ = p)
    (w_v : New.FinPlace L) (hw_v : w_v.below F = v) (hw_v_q : w_v.q = v.q)
    (hw_v_uniq : ∀ w : New.FinPlace L, w.below F = v → w = w_v)
    (x : (New.LocField v)ˣ) (hx : Valued.v x.val = WithZero.exp (-1))
    (hx_norm : x ∈ (localNormAt hw_v).range)
    (hS_split : ∀ u ∈ Q.S, u ≠ v →
      (∀ w : New.FinPlace L, w.below F = u → w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u))
    (hS_tame : ∀ u : New.FinPlace F, (2 : 𝓞 F) ∈ u.asIdeal ∨ (p : 𝓞 F) ∈ u.asIdeal → u ∈ Q.S) :
    ∃ Q_L : QuatOrdinaryData ℓ L k O' ι w_v,
      Q_L.α_v = Q.α_v ∧
      Q_L.ω = Q.ω.comp (Units.map (New.adeleNorm F L)) ∧
      ∀ w : New.FinPlace L, w ∉ Q_L.S →
        w.below F ∉ Q.S ∧
        (w.q = (w.below F).q → Q_L.a_T w = Q.a_T (w.below F) ∧ Q_L.a_S w = Q.a_S (w.below F)) := by
  classical
  let D_L := baseChangeQuat Q.D L
  let ω_L := Q.ω.comp (Units.map (New.adeleNorm F L))
  let φ_L : ∀ w : New.FinPlace L,
      D_L.atFinPlace w ≃ₐ[New.LocField w] Matrix (Fin 2) (Fin 2) (New.LocField w) :=
    fun w ↦ baseChangeFinSplit Q.D (rfl : w.below F = w.below F) (Q.φ (w.below F))
  obtain ⟨S, C, hC_ne, htrace_id⟩ :=
    quat_twisted_trace_identity hk3 Q hp hdeg σ hσ_ord w_v hw_v hw_v_q hw_v_uniq x hx hx_norm
      hS_split hS_tame
  have hD_L_def : D_L.IsDefiniteQuat := isDefiniteQuat_baseChange Q.D Q.D_def
  let V_L := DefiniteQuatFormsChar D_L k S.K_L ω_L
  let V_F (i : Fin p) := DefiniteQuatFormsChar Q.D k S.K'_F (Q.ω * S.η ^ i.1)
  have : Module.Finite ℂ V_L :=
    (definite_quat_finiteDimensional D_L hD_L_def S.𝒪_L S.K_L S.K_L_open S.K_L_le k ω_L).2
  have hK'_F_le : S.K'_F ≤ Q.D.adelicOrderUnits Q.𝒪 := S.K'_F_le.trans Q.K_le
  have : ∀ i : Fin p, Module.Finite ℂ (V_F i) := fun i ↦
    (definite_quat_finiteDimensional Q.D Q.D_def Q.𝒪 S.K'_F S.K'_F_open hK'_F_le k _).2
  have hfin_L : ∀ g : D_L.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K_L S.K_L g) :=
    finite_decompQuotient_of_isOpen_le D_L S.𝒪_L S.K_L S.K_L_open S.K_L_le
  have hfin_F : ∀ g : Q.D.QuatAdelic, Finite (DoubleCoset.DecompQuotient S.K'_F S.K'_F g) :=
    finite_decompQuotient_of_isOpen_le Q.D Q.𝒪 S.K'_F S.K'_F_open hK'_F_le
  have hsplit_F : ∀ u : New.FinPlace F, ∀ g ∈ S.K'_F,
      Q.D.singleQuatUnit u (Q.D.evalAt u g) ∈ S.K'_F :=
    singleQuatUnit_evalAt_mem Q.D Q.𝒪 S.K'_F Q.φ S.K'_F_loc S.K'_F_prod
  have hsplit_L : ∀ w : New.FinPlace L, ∀ g ∈ S.K_L,
      D_L.singleQuatUnit w (D_L.evalAt w g) ∈ S.K_L :=
    singleQuatUnit_evalAt_mem D_L S.𝒪_L S.K_L φ_L S.K_L_loc S.K_L_prod
  have hK_iff : ∀ g : D_L.QuatAdelic, g ∈ S.K_L ↔ galoisAdelic Q.D σ g ∈ S.K_L :=
    galoisAdelic_mem_iff_of_orderOf Q.D σ hp.pos hσ_ord S.K_L S.K_L_gal
  have hK_symm : ∀ g ∈ S.K_L, galoisAdelic Q.D σ.symm g ∈ S.K_L := fun g hg ↦
    (hK_iff (galoisAdelic Q.D σ.symm g)).mpr
      (by rwa [show galoisAdelic Q.D σ (galoisAdelic Q.D σ.symm g) = g from
        (galoisAdelic Q.D σ).apply_symm_apply g])
  let hstab_F (i : Fin p) (g : Q.D.QuatAdelic) :
      ∀ f ∈ V_F i, quatHeckeOp g S.K'_F f ∈ V_F i :=
    fun _ hf ↦ quatHeckeOp_mem_definiteQuatFormsChar Q.D k S.K'_F _ g (hfin_F g) hf
  let hstab_L (g : D_L.QuatAdelic) :
      ∀ f ∈ V_L, quatHeckeOp g S.K_L f ∈ V_L :=
    fun _ hf ↦ quatHeckeOp_mem_definiteQuatFormsChar D_L k S.K_L ω_L g (hfin_L g) hf
  let U_v_F (i : Fin p) : Module.End ℂ (V_F i) :=
    (quatHeckeOp (Q.D.diagAtPlace v (Q.φ v) x 1) S.K'_F).restrict (hstab_F i _)
  let U_aux_F (i : Fin p) (u : New.FinPlace F) : Module.End ℂ (V_F i) :=
    (quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (S.x_aux u) 1) S.K'_F).restrict (hstab_F i _)
  let T_F (i : Fin p) (u : New.FinPlace F) : Module.End ℂ (V_F i) :=
    (quatHeckeOp (Q.D.diagAtPlace u (Q.φ u) (New.uniformizer u) 1) S.K'_F).restrict (hstab_F i _)
  let U_v_L : Module.End ℂ V_L :=
    (quatHeckeOp (D_L.diagAtPlace w_v (φ_L w_v) (New.uniformizer w_v) 1) S.K_L).restrict (hstab_L _)
  let U_aux_L (u : New.FinPlace F) : Module.End ℂ V_L :=
    (quatHeckeOp (D_L.diagAtPlace (S.w_aux u) (φ_L (S.w_aux u)) (New.uniformizer (S.w_aux u)) 1)
      S.K_L).restrict (hstab_L _)
  let T_L (w : New.FinPlace L) : Module.End ℂ V_L :=
    (quatHeckeOp (D_L.diagAtPlace w (φ_L w) (New.uniformizer w) 1) S.K_L).restrict (hstab_L _)
  let hstab_I : ∀ f ∈ V_L, galoisIntertwiner Q.D σ k f ∈ V_L :=
    fun _ hf ↦ galoisIntertwiner_mem_definiteQuatFormsChar Q.D σ k S.K_L hK_symm Q.ω hf
  let I : Module.End ℂ V_L := (galoisIntertwiner Q.D σ k).restrict hstab_I
  let Split : Set (New.FinPlace F) :=
    {u | u ∉ Q.S ∧ (∀ w : New.FinPlace L, w.below F = u → w ∉ S.S_L ∧ w.q = u.q) ∧
      (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u)}
  let Off : Set (New.FinPlace L) := {w | w ∉ S.S_L}
  let π : New.FinPlace L ≃ New.FinPlace L :=
    { toFun := New.FinPlace.comap σ.symm.toRingHom, invFun := New.FinPlace.comap σ.toRingHom
      left_inv := comap_comp_eq_self σ.symm.toRingHom σ.toRingHom (fun x ↦ σ.symm_apply_apply x)
      right_inv := comap_comp_eq_self σ.toRingHom σ.symm.toRingHom (fun x ↦ σ.apply_symm_apply x) }
  have hOff_iff : ∀ w : New.FinPlace L, w ∈ Off ↔ w.below F ∉ Q.S ∧ w.below F ∉ S.Ram_aux := fun w ↦ by
    refine ⟨fun hw ↦ ⟨fun hS ↦ hw (S.S_sub_SL w hS), fun hR ↦ ?_⟩,
      fun ⟨hS, hR⟩ ↦ ((S.unram_off_SL (w.below F) hS hR).2.1 w rfl).1⟩
    rcases S.Ram_aux_props (w.below F) hR with ⟨_, _, _, hw_SL, _, hw_uniq, _⟩
    exact hw (hw_uniq w rfl ▸ hw_SL)
  have hπ_Off : ∀ w, w ∈ Off ↔ π w ∈ Off := fun w ↦ by
    rw [hOff_iff, hOff_iff, show (π w).below F = w.below F from comap_below σ.symm w]
  have hcomm_F : ∀ (i : Fin p) {u₁ u₂ : New.FinPlace F} (_ : u₁ ≠ u₂) m₁ m₂,
      Commute ((quatHeckeOp (Q.D.singleQuatUnit u₁ m₁) S.K'_F).restrict (hstab_F i _))
        ((quatHeckeOp (Q.D.singleQuatUnit u₂ m₂) S.K'_F).restrict (hstab_F i _)) := by
    intro i u₁ u₂ hne m₁ m₂; rw [Commute, SemiconjBy]; ext f : 1; apply Subtype.ext
    exact quatHeckeOp_comm_of_ne Q.D S.K'_F hne m₁ m₂ (hfin_F _) (hfin_F _)
      (hsplit_F u₁) (hsplit_F u₂) f.2.1.2.2
  have hcomm_L : ∀ {w₁ w₂ : New.FinPlace L} (_ : w₁ ≠ w₂) m₁ m₂,
      Commute ((quatHeckeOp (D_L.singleQuatUnit w₁ m₁) S.K_L).restrict (hstab_L _))
        ((quatHeckeOp (D_L.singleQuatUnit w₂ m₂) S.K_L).restrict (hstab_L _)) := by
    intro w₁ w₂ hne m₁ m₂; rw [Commute, SemiconjBy]; ext f : 1; apply Subtype.ext
    exact quatHeckeOp_comm_of_ne D_L S.K_L hne m₁ m₂ (hfin_L _) (hfin_L _)
      (hsplit_L w₁) (hsplit_L w₂) f.2.1.2.2
  have hI_aux : ∀ u ∈ S.Ram_aux, I ∘ₗ U_aux_L u = U_aux_L u ∘ₗ I := by
    intro u hu
    rcases S.Ram_aux_props u hu with ⟨_, hu_b, _, _, _, hu_uniq, hu_loc, _⟩
    have hw_fix : New.FinPlace.comap σ.symm.toRingHom (S.w_aux u) = S.w_aux u :=
      hu_uniq _ ((comap_below σ.symm (S.w_aux u)).trans hu_b)
    have hlev : IsLocalLevelAt D_L S.K_L (S.w_aux u) (φ_L (S.w_aux u)) (locK1 (S.w_aux u) 1) := by
      refine ⟨fun g hg ↦ ?_, fun k' hk' ↦ hu_loc ▸ ((S.K_L_prod k').mp hk').2 (S.w_aux u)⟩
      have hg' : g ∈ S.K_L_loc (S.w_aux u) := hu_loc.symm ▸ hg
      refine (S.K_L_prod _).mpr ⟨fun w' ↦ ?_, fun w' ↦ ?_⟩
      · by_cases h : w' = S.w_aux u
        · subst h; rw [evalAt_singleQuatUnit_same, ← map_inv, evalAt_singleQuatUnit_same]
          exact ⟨S.K_L_loc_order _ g hg', S.K_L_loc_order _ g⁻¹ (inv_mem hg')⟩
        · rw [evalAt_singleQuatUnit_ne D_L h, ← map_inv, evalAt_singleQuatUnit_ne D_L h]
          exact ⟨Subring.one_mem _, Subring.one_mem _⟩
      · by_cases h : w' = S.w_aux u
        · subst h; rw [evalAt_singleQuatUnit_same]
          rwa [show Units.map (φ_L (S.w_aux u)).toMonoidHom
            (Units.map (φ_L (S.w_aux u)).symm.toMonoidHom g) = g from by ext1; simp]
        · rw [evalAt_singleQuatUnit_ne D_L h, map_one]; exact Subgroup.one_mem _
    ext f : 1; apply Subtype.ext
    exact galoisIntertwiner_quatHeckeU Q.D σ k Q.φ S.K_L hK_iff hfin_L (S.w_aux u) hw_fix 1 hlev
      f.2.1.2.2
  let i₀ : Fin p := ⟨0, hp.pos⟩
  let f₀ : V_F i₀ := ⟨S.f_aux, by dsimp [V_F, i₀]; rw [pow_zero, mul_one]; exact S.f_aux_mem⟩
  have hgood : ∀ s : Finset (New.FinPlace F),
      ∃ q₀ ∈ Split, q₀ ∉ s ∧ Q.a_T q₀ ≠ 0 ∧ ∃ w₀ ∈ Off, w₀.below F = q₀ := by
    intro s
    obtain ⟨q₀, hq₀_bad, _, _, hq₀_ne, hq₀_q, w₁, w₂, hne, hw₁, hw₂⟩ :=
      exists_good_split_prime_trace_ne_zero (ℓ := ℓ) hι hρ_cont (a_T := Q.a_T)
        (S_bad := S_bad ∪ s ∪ S.Ram_aux.toFinset)
        (fun u hu ↦ ha_T u (fun h ↦ hu (Finset.mem_union_left _ (Finset.mem_union_left _ h))))
        hp hdeg
    have hq₀_QS : q₀ ∉ Q.S := fun h ↦
      hq₀_bad (Finset.mem_union_left _ (Finset.mem_union_left _ (hS_le h)))
    have hq₀_Ram : q₀ ∉ S.Ram_aux := fun h ↦
      hq₀_bad (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
    have h_off : ∀ w : New.FinPlace L, w.below F = q₀ → w ∉ S.S_L ∧ w.q = q₀.q := fun w hw ↦
      ⟨((S.unram_off_SL q₀ hq₀_QS hq₀_Ram).2.1 w hw).1, hq₀_q w hw⟩
    exact ⟨q₀, ⟨hq₀_QS, h_off, w₁, w₂, hne, hw₁, hw₂⟩,
      fun h ↦ hq₀_bad (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
      hq₀_ne, w₁, (h_off w₁ hw₁).1, hw₁⟩
  obtain ⟨v_L, a_L, hv_L_ne, hv_L_v, hv_L_T, ha_L⟩ :=
    exists_twisted_trace_joint_eigenvector S.Ram_aux S.Ram_aux_nodup Split Off (·.below F) π
      hπ_Off (fun _ _ h _ ↦ exists_iterate_comap_eq hdeg σ hσ_ord h)
      (by rintro u ⟨_, h_all, w₁, _, _, hw₁, _⟩; exact ⟨w₁, (h_all w₁ hw₁).1, hw₁⟩)
      U_v_F U_aux_F T_F
      (fun i u hu ↦ hcomm_F i (fun heq ↦ (S.Ram_aux_props u hu).1 (by rw [← heq]; exact Q.v_mem_S)) _ _)
      (fun i u hu ↦ hcomm_F i (fun heq ↦ hu.1 (by rw [← heq]; exact Q.v_mem_S)) _ _)
      (fun i u₁ _ u₂ _ ↦ if h : u₁ = u₂ then by subst h; exact Commute.refl _ else hcomm_F i h _ _)
      (fun i u₁ hu₁ u₂ hu₂ ↦ hcomm_F i (fun heq ↦ by
        subst heq; obtain ⟨w₁, w₂, hne, hw₁, hw₂⟩ := hu₂.2.2
        rcases S.Ram_aux_props u₁ hu₁ with ⟨_, _, _, _, _, huniq, _⟩
        exact hne ((huniq w₁ hw₁).trans (huniq w₂ hw₂).symm)) _ _)
      (fun i u₁ _ u₂ _ ↦ if h : u₁ = u₂ then by subst h; exact Commute.refl _ else hcomm_F i h _ _)
      U_v_L U_aux_L T_L
      (fun u hu ↦ hcomm_L (fun heq ↦ by
        rcases S.Ram_aux_props u hu with ⟨hu_S, hu_b, _⟩
        exact hu_S (by rw [← hu_b, ← heq, hw_v]; exact Q.v_mem_S)) _ _)
      (fun w hw ↦ hcomm_L (fun heq ↦ hw (by rw [← heq]; exact S.wv_mem_SL)) _ _)
      (fun u₁ _ u₂ _ ↦ if h : S.w_aux u₁ = S.w_aux u₂ then by
        exact (by rintro _ _ rfl; exact Commute.refl _ :
          ∀ w₁ w₂, w₁ = w₂ → Commute
            ((quatHeckeOp (D_L.diagAtPlace w₁ (φ_L w₁) (New.uniformizer w₁) 1) S.K_L).restrict (hstab_L _))
            ((quatHeckeOp (D_L.diagAtPlace w₂ (φ_L w₂) (New.uniformizer w₂) 1) S.K_L).restrict (hstab_L _)))
          _ _ h
        else hcomm_L h _ _)
      (fun u hu w hw ↦ hcomm_L (fun heq ↦ hw (by rw [← heq]; exact (S.Ram_aux_props u hu).2.2.2.1)) _ _)
      (fun w₁ _ w₂ _ ↦ if h : w₁ = w₂ then by subst h; exact Commute.refl _ else hcomm_L h _ _)
      I (by ext f : 1; apply Subtype.ext
            exact galoisIntertwiner_quatHeckeU Q.D σ k Q.φ S.K_L hK_iff hfin_L w_v
              (hw_v_uniq _ ((comap_below σ.symm w_v).trans hw_v)) S.r_w S.level_at_wv f.2.1.2.2)
      hI_aux (fun w hw ↦ by
        ext f : 1; apply Subtype.ext
        exact galoisIntertwiner_quatHeckeT Q.D σ k Q.φ S.K_L hK_iff hfin_L w
          (S.maxCompact_off_SL (π w) ((hπ_Off w).mp hw)) f.2.1.2.2)
      (ι Q.α_v) (Q.α_v_unit.map ι).ne_zero S.lam_aux (fun u hu ↦ (S.f_aux_U_aux u hu).1)
      Q.a_T i₀ f₀ (fun h ↦ S.f_aux_ne (congrArg Subtype.val h)) (Subtype.ext S.f_aux_U_v)
      (fun u hu ↦ Subtype.ext (S.f_aux_U_aux u hu).2)
      (fun u hu ↦ Subtype.ext (S.f_aux_T_off u hu.1 (fun w hw ↦ (hu.2.1 w hw).1)))
      hgood C hC_ne S.r₀ (fun q₀ hq₀ w₀ _ hw₀ M hM M_aux hM_aux T w_pick hT e ↦ by
        have hT_props : ∀ u ∈ T, u ∉ Q.S ∧ u ≠ q₀ ∧ (w_pick u).below F = u ∧
            (w_pick u).q = u.q ∧ w_pick u ∉ S.S_L ∧
            ∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = u ∧ w₂.below F = u := fun u hu ↦ by
          obtain ⟨hu_sp, hne, hwo, hwb⟩ := hT u hu
          exact ⟨hu_sp.1, hne, hwb, (hu_sp.2.1 _ hwb).2, hwo, hu_sp.2.2⟩
        obtain ⟨op_F, op_L, hop_F, hop_L, htr⟩ := htrace_id q₀ w₀ hq₀.1
          (fun w hw ↦ hq₀.2.1 w hw) hq₀.2.2 hw₀ M hM M_aux hM_aux T w_pick hT_props e
        have hop_L_eq : op_L =
            I ∘ₗ T_L w₀ ∘ₗ (U_v_L ^ M) ∘ₗ (S.Ram_aux.map fun u ↦ U_aux_L u ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦ T_L (w_pick u) ^ e u).prod := by
          ext f : 1; apply Subtype.ext; rw [hop_L f]
          simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, I, T_L, U_v_L, U_aux_L]
          rw [restrict_pow_coe, restrict_list_prod_pow_coe, restrict_list_prod_pow_coe]; rfl
        have hop_F_eq : ∀ i : Fin p, op_F i =
            T_F i q₀ ∘ₗ (U_v_F i ^ M) ∘ₗ (S.Ram_aux.map fun u ↦ U_aux_F i u ^ M_aux u).prod ∘ₗ
              (T.map fun u ↦ T_F i u ^ e u).prod := by
          intro i; ext f : 1; apply Subtype.ext; rw [hop_F i f]
          simp only [LinearMap.comp_apply, LinearMap.coe_restrict_apply, T_F, U_v_F, U_aux_F]
          rw [restrict_pow_coe, restrict_list_prod_pow_coe, restrict_list_prod_pow_coe]; rfl
        rw [← hop_L_eq]; simpa [hop_F_eq] using htr)
  refine ⟨{
    D := D_L, D_def := hD_L_def, 𝒪 := S.𝒪_L, φ := φ_L, localOrder_at_v := S.localOrder_at_wv
    K := S.K_L, K_open := S.K_L_open, K_le := S.K_L_le, S := S.S_L, v_mem_S := S.wv_mem_SL
    maxCompact_off := S.maxCompact_off_SL, r_v := S.r_w, r_v_pos := S.r_w_pos
    level_at_v := S.level_at_wv, ω := ω_L, ω_open := omega_pullback_open Q.ω Q.ω_open
    ω_principal := omega_pullback_principal k Q.ω Q.ω_principal
    ω_unit_vals_O' := omega_pullback_unit_vals_O' Q.ω hw_v hw_v_q Q.ω_unit_vals_O'
    ω_unif_val_O' := omega_pullback_unif_val_O' Q.ω hw_v hw_v_q Q.ω_unit_vals_O' Q.ω_unif_val_O'
    f_D := v_L.1, f_D_mem := v_L.2, f_D_ne := fun h ↦ hv_L_ne (Subtype.ext h), a_T := a_L
    a_S := fun w ↦ (ω_L (New.locIdele w (New.uniformizer w)) : ℂ)
    heckeT_off := fun w hw ↦ congrArg Subtype.val (hv_L_T w hw)
    heckeS_off := fun w _ ↦ by
      funext g
      change v_L.1 (g * D_L.diagAtPlace w (φ_L w) (New.uniformizer w) (New.uniformizer w)) =
        (ω_L (New.locIdele w (New.uniformizer w)) : ℂ) • v_L.1 g
      rw [diagAtPlace_diag_eq_scalarAdelic]
      exact v_L.2.2 (New.locIdele w (New.uniformizer w)) g
    a_S_eq_ω := fun _ _ ↦ rfl, α_v := Q.α_v, α_v_unit := Q.α_v_unit
    heckeU_v := congrArg Subtype.val hv_L_v
  }, rfl, rfl, fun w hw ↦ ?_⟩
  have hu_S : w.below F ∉ Q.S := fun h ↦ hw (S.S_sub_SL w h)
  refine ⟨hu_S, fun hw_q ↦ ?_⟩
  have hu_ram : w.below F ∉ S.Ram_aux := fun h ↦ by
    rcases S.Ram_aux_props (w.below F) h with ⟨_, _, _, hw_SL, _, hw_uniq, _⟩
    exact hw (hw_uniq w rfl ▸ hw_SL)
  have hunram := S.unram_off_SL (w.below F) hu_S hu_ram
  have hsplit_case : (∃ w₁ w₂ : New.FinPlace L, w₁ ≠ w₂ ∧ w₁.below F = w.below F ∧ w₂.below F = w.below F) ∧
      ∀ w' : New.FinPlace L, w'.below F = w.below F → w'.q = (w.below F).q := by
    rcases hunram.2.2 with hpair | hqp
    · exact hpair
    · exfalso
      have h1 : (w.below F).q ^ p = (w.below F).q := (hqp w rfl).symm.trans hw_q
      have h2 : (w.below F).q < (w.below F).q ^ p := by
        simpa using Nat.pow_lt_pow_right (New.FinPlace.one_lt_q (w.below F)) hp.one_lt
      omega
  have hu_split : w.below F ∈ Split :=
    ⟨hu_S, fun w' hw' ↦ ⟨(hunram.2.1 w' hw').1, hsplit_case.2 w' hw'⟩, hsplit_case.1⟩
  refine ⟨ha_L w hw hu_split, ?_⟩
  rw [Q.a_S_eq_ω (w.below F) hu_S]
  exact omega_pullback_unif_eq_of_split Q.D k Q.K Q.ω Q.f_D_mem Q.f_D_ne (Q.φ (w.below F))
    (Q.maxCompact_off (w.below F) hu_S) rfl hw_q

end CyclicStep

end Lib.HilbertGalois.BaseChange
