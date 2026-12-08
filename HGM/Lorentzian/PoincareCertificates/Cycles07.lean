import HGM.Lorentzian.PoincareCertificates.DataVecs
import HGM.Lorentzian.PoincareCertificates.DataMats
import HGM.Lorentzian.PoincareCertificates.DataCycles

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

set_option maxRecDepth 4000 in
theorem cyclesShard07_ok : checkCyclesRange p_SVec fp_SVec allMatsTree rTree rfTree invTree genuineAdjTree allCyclesTree 2541 363 = true := by decide +kernel
end HGM.Lorentzian.PoincareCertificates
