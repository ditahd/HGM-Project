import HGM.Lorentzian.PoincareCertificates.DataVecs
import HGM.Lorentzian.PoincareCertificates.DataCycles

noncomputable section

open HGM.Lorentzian.PolyhedralCertFast
open HGM.Lorentzian.PoincareCertFast

namespace HGM.Lorentzian.PoincareCertificates

private abbrev cw := CovWitness.mk

private def c_655_c0 : List CovWitness := [cw 0 8641 0 3 8641 0,cw 0 8572 1 2 8643 1,cw 0 8416 1 2 8642 1,cw 0 8642 0 2 8416 2,cw 0 8643 0 2 8572 2,cw 0 8644 0 2 8645 1,cw 0 8645 0 2 8644 1,cw 0 8646 0 2 8647 1,cw 0 8647 0 2 8646 1,cw 0 560 2 2 648 2,cw 0 6066 2 2 6087 2,cw 0 8648 0 3 8649 1,cw 0 7508 2 2 7532 2,cw 0 8641 2 2 8641 1,cw 0 8649 0 2 8648 1,cw 0 7400 1 2 8650 1,cw 0 8650 0 2 7400 2,cw 0 8640 1 2 8651 1,cw 0 8651 0 2 8640 2,cw 0 8620 1 2 8652 1,cw 0 8652 0 2 8620 2]
private def c_655 : List (List CovWitness) := [c_655_c0]
private def c_656_c0 : List CovWitness := [cw 0 8096 1 3 3687 1,cw 0 8573 1 3 3689 1,cw 2 3908 1 2 3686 1,cw 2 3928 1 2 3685 1,cw 2 3595 1 2 3688 1,cw 0 8625 1 3 3690 1,cw 0 8633 1 3 3691 1,cw 0 8637 1 3 3692 1,cw 2 3618 1 2 3693 1,cw 0 8101 1 3 3696 1,cw 2 3611 1 2 3698 1,cw 0 7223 2 2 3662 1]
private def c_656 : List (List CovWitness) := [c_656_c0]
private def c_657_c0 : List CovWitness := [cw 2 1773 1 2 1660 1]
private def c_657 : List (List CovWitness) := [c_657_c0]
private def c_658 : List (List CovWitness) := []
private def c_659_c0 : List CovWitness := [cw 2 8099 1 2 7399 2]
private def c_659 : List (List CovWitness) := [c_659_c0]
private def c_660_c0 : List CovWitness := [cw 0 4525 1 3 8575 1,cw 0 4577 1 3 8576 1,cw 2 8639 1 2 8574 1]
private def c_660 : List (List CovWitness) := [c_660_c0]
private def c_661_c0 : List CovWitness := [cw 0 8654 0 3 6639 1,cw 2 6979 1 2 6635 1,cw 2 6888 1 2 6636 1,cw 0 8655 0 3 6637 1,cw 0 8656 0 3 6638 1,cw 0 8657 0 2 6640 1]
private def c_661 : List (List CovWitness) := [c_661_c0]
private def c_662_c0 : List CovWitness := [cw 0 8428 1 3 7716 1,cw 2 7819 1 2 7714 1,cw 0 8480 1 3 7715 1]
private def c_662 : List (List CovWitness) := [c_662_c0]
private def c_663_c0 : List CovWitness := [cw 0 3594 1 3 8417 1,cw 0 8658 0 3 8429 1,cw 0 8084 1 3 8418 1,cw 0 4645 1 3 8419 1,cw 0 7907 1 3 8420 1,cw 0 8050 1 3 8427 1,cw 0 7860 1 3 8426 1,cw 0 8038 1 3 8422 1,cw 0 8659 0 3 8423 1,cw 0 8024 1 3 8425 1,cw 0 8660 0 3 8421 1,cw 2 8514 1 2 7232 2,cw 2 8490 1 3 7325 2,cw 0 8661 0 3 8424 1,cw 0 8662 0 3 8431 1,cw 0 7948 1 3 8430 1,cw 2 8468 1 2 1795 2,cw 0 8663 0 3 8433 1,cw 0 8664 0 3 8432 1,cw 2 8538 1 2 8434 1,cw 0 8665 0 3 8438 1,cw 0 7869 1 3 8435 1,cw 0 8666 0 3 8436 1,cw 0 8667 0 3 8437 1,cw 2 8533 1 2 8439 1]
private def c_663 : List (List CovWitness) := [c_663_c0]
private def c_664 : List (List CovWitness) := []
private def c_665 : List (List CovWitness) := []
private def c_666 : List (List CovWitness) := []
private def c_667 : List (List CovWitness) := []
private def c_668 : List (List CovWitness) := []
private def c_669 : List (List CovWitness) := []
private def c_670 : List (List CovWitness) := []
private def c_671_c0 : List CovWitness := [cw 0 1796 1 2 8669 1,cw 0 8669 0 2 1796 2,cw 0 8334 1 2 8670 1,cw 0 8670 0 2 8334 2,cw 0 7187 1 3 8671 1,cw 0 8671 0 2 7187 2,cw 0 7401 1 2 8672 1,cw 0 8672 0 2 7401 2,cw 0 7333 1 2 8680 1,cw 0 7258 1 2 8674 1,cw 0 8673 0 2 8677 1,cw 0 8674 0 2 7258 2,cw 0 8675 0 3 8676 1,cw 0 8676 0 2 8675 1,cw 0 8677 0 3 8673 1,cw 0 8678 0 2 7302 2,cw 0 8679 0 2 7233 2,cw 0 8680 0 2 7333 2,cw 0 7233 1 3 8679 1,cw 0 8654 2 2 6639 2,cw 0 8681 0 3 8684 1,cw 0 8682 0 3 8683 1,cw 0 8683 0 2 8682 1,cw 0 8684 0 2 8681 1,cw 2 7944 2 3 8668 1,cw 0 8685 0 2 8686 1,cw 0 8686 0 2 8685 1,cw 0 8687 0 2 8688 1,cw 0 8688 0 3 8687 1,cw 0 7265 2 2 7267 2,cw 0 8689 0 3 8692 1,cw 0 8690 0 2 8691 1,cw 0 8691 0 2 8690 1,cw 0 8692 0 2 8689 1,cw 0 8693 0 2 8694 1,cw 0 8694 0 3 8693 1,cw 0 7302 1 3 8678 1]
private def c_671 : List (List CovWitness) := [c_671_c0]
private def c_672_c0 : List CovWitness := [cw 0 3933 1 2 3933 1,cw 0 7593 1 3 3934 1,cw 2 4133 1 2 3935 1,cw 0 8695 0 2 3945 1,cw 0 8696 0 2 3936 1,cw 2 4000 1 2 3917 1,cw 0 8697 0 2 3943 1,cw 0 8698 0 2 3941 1,cw 0 8699 0 2 3940 1,cw 0 8700 0 2 3942 1,cw 2 4207 1 2 3944 1,cw 2 4398 1 2 3939 1,cw 0 8653 2 2 3932 1,cw 2 4027 1 2 3929 1,cw 2 7942 2 2 3926 1,cw 2 4248 1 2 3946 1,cw 2 4057 1 2 3924 1,cw 0 8701 0 2 3947 1,cw 2 4121 1 2 3922 1,cw 0 5046 2 2 3912 1]
private def c_672 : List (List CovWitness) := [c_672_c0]
private def c_673_c0 : List CovWitness := [cw 2 2126 1 2 1797 1,cw 2 4790 1 2 1806 1,cw 2 4951 1 2 1805 1,cw 0 8703 0 2 1803 1,cw 2 3403 1 2 1804 1,cw 0 8704 0 2 1801 1,cw 2 2490 1 2 1812 1,cw 2 2451 1 2 1802 1,cw 2 2332 1 2 1807 1,cw 2 5560 1 2 1798 1,cw 2 5133 1 2 1793 1,cw 2 2535 1 2 1794 1,cw 2 2010 1 2 1791 1,cw 2 2373 1 2 1790 1,cw 2 1969 1 2 1788 1,cw 0 5045 2 2 1782 1,cw 0 2369 2 2 1777 1]
private def c_673 : List (List CovWitness) := [c_673_c0]
private def c_674 : List (List CovWitness) := []
private def c_675 : List (List CovWitness) := []
private def c_676_c0 : List CovWitness := [cw 0 6985 1 2 8618 1,cw 0 6060 2 2 6061 2,cw 0 8705 0 2 7351 2,cw 2 8619 1 2 6632 2,cw 0 7759 2 2 6960 2,cw 0 6753 2 2 6799 2,cw 0 7016 2 2 7028 2]
private def c_676 : List (List CovWitness) := [c_676_c0]
private def c_677_c0 : List CovWitness := [cw 2 7054 1 2 6983 1,cw 2 7176 1 2 6621 2,cw 0 5974 2 2 5983 2,cw 0 8706 0 3 6987 1,cw 0 8595 2 2 6691 2,cw 0 8612 2 2 6852 2,cw 0 7752 2 2 6966 2,cw 2 6302 2 0 6310 2,cw 0 6703 2 2 6817 2,cw 0 6994 2 2 6972 1,cw 0 6854 2 2 6876 2,cw 2 4731 2 2 6969 1,cw 0 3565 2 2 6846 2]
private def c_677 : List (List CovWitness) := [c_677_c0]
private def c_678 : List (List CovWitness) := []
private def c_679 : List (List CovWitness) := []
private def c_680_c0 : List CovWitness := [cw 0 7751 2 2 3590 1,cw 2 3622 1 2 3582 1,cw 2 3649 1 2 3585 1,cw 0 6696 2 2 3586 1]
private def c_680 : List (List CovWitness) := [c_680_c0]
private def c_681_c0 : List CovWitness := [cw 0 7758 2 2 6961 2]
private def c_681 : List (List CovWitness) := [c_681_c0]
private def c_682_c0 : List CovWitness := [cw 2 6891 1 2 6887 1,cw 2 6300 2 0 6301 2,cw 0 6702 2 2 6820 2]
private def c_682 : List (List CovWitness) := [c_682_c0]
private def c_683 : List (List CovWitness) := []
private def c_684_c0 : List CovWitness := [cw 0 6011 2 2 6012 2,cw 0 8707 0 2 7402 2,cw 0 8708 0 2 7354 2,cw 0 8598 2 2 6686 2,cw 0 8613 2 2 6851 2,cw 0 7754 2 2 6964 2,cw 0 6728 2 2 6806 2,cw 0 3568 2 2 6844 2]
private def c_684 : List (List CovWitness) := [c_684_c0]
private def c_685_c0 : List CovWitness := [cw 0 8596 2 2 6694 2,cw 0 6705 2 2 6819 2]
private def c_685 : List (List CovWitness) := [c_685_c0]
private def c_686_c0 : List CovWitness := [cw 0 8656 2 2 6638 2,cw 0 8606 2 2 6684 2,cw 0 7769 2 2 6958 2,cw 0 6792 2 2 6795 2]
private def c_686 : List (List CovWitness) := [c_686_c0]
private def c_687_c0 : List CovWitness := [cw 0 5535 1 0 5526 1,cw 0 4644 1 0 5532 1,cw 0 5544 1 0 5533 1,cw 0 5726 1 0 5531 1,cw 0 5733 1 0 5530 1,cw 0 6698 2 0 5529 1]
private def c_687 : List (List CovWitness) := [c_687_c0]
private def c_688_c0 : List CovWitness := [cw 0 6109 2 2 6110 2,cw 0 8605 2 2 6682 2,cw 0 7764 2 2 6951 2,cw 0 687 2 2 690 2]
private def c_688 : List (List CovWitness) := [c_688_c0]
private def c_689_c0 : List CovWitness := [cw 0 6103 2 2 6105 2,cw 0 8655 2 2 6637 2,cw 0 8604 2 2 6680 2,cw 0 7763 2 2 6950 2]
private def c_689 : List (List CovWitness) := [c_689_c0]
private def c_690_c0 : List CovWitness := [cw 0 8711 0 3 7201 1,cw 0 8712 0 2 7199 1,cw 0 8713 0 2 7200 1,cw 2 7172 1 2 7185 1,cw 2 3923 2 3 7174 1,cw 2 7254 1 3 7197 1,cw 0 8714 0 3 7194 1,cw 0 8715 0 2 7191 1,cw 0 8716 0 2 7193 1,cw 0 8717 0 3 7209 1,cw 0 8718 0 3 7192 1,cw 0 8719 0 3 7196 1,cw 2 7226 1 2 7190 1,cw 0 8709 2 2 7186 1,cw 0 8720 0 2 7188 1,cw 0 8123 2 2 7183 1,cw 2 322 2 0 323 2,cw 0 7866 2 2 7182 1,cw 0 8721 0 3 7202 1,cw 0 7753 2 2 6965 2,cw 0 7681 2 2 7180 1,cw 2 6973 2 2 7178 1,cw 0 7264 2 2 7179 1,cw 0 8722 0 3 7206 1,cw 0 8723 0 3 7205 1,cw 0 6714 2 2 6815 2,cw 0 6209 2 2 7175 1,cw 0 6649 2 2 7177 1,cw 2 7305 1 2 7195 1,cw 0 3566 2 3 6845 2]
private def c_690 : List (List CovWitness) := [c_690_c0]
private def c_691_c0 : List CovWitness := [cw 0 8725 0 3 8733 1,cw 0 7330 1 2 8732 1,cw 0 7257 1 2 8729 1,cw 0 8726 0 2 8728 1,cw 0 8727 0 2 7235 2,cw 0 8728 0 3 8726 1,cw 0 8729 0 2 7257 2,cw 0 8730 0 3 8731 1,cw 0 8731 0 2 8730 1,cw 0 8732 0 2 7330 2,cw 2 3936 2 0 8696 2,cw 0 7235 1 3 8727 1,cw 0 8733 0 2 8725 1,cw 0 8711 2 2 7201 2,cw 0 7762 2 2 6959 2,cw 2 7891 2 3 8724 1,cw 0 8734 0 2 8737 1,cw 0 8735 0 3 8736 1,cw 0 8736 0 2 8735 1,cw 0 7266 2 2 7272 2,cw 0 6762 2 2 6796 2,cw 0 8737 0 3 8734 1]
private def c_691 : List (List CovWitness) := [c_691_c0]
private def c_692_c0 : List CovWitness := [cw 0 8743 0 2 4146 1,cw 0 8744 0 2 4147 1,cw 0 8745 0 2 4138 1,cw 0 8746 0 2 4144 1,cw 0 8747 0 2 4141 1,cw 0 8748 0 2 4142 1,cw 0 8749 0 2 4140 1,cw 0 8750 0 2 4143 1,cw 2 4253 1 2 4145 1,cw 2 4209 1 2 4139 1,cw 2 3910 2 2 4127 1,cw 0 8751 0 2 4148 1,cw 2 4239 1 2 4134 1,cw 2 4081 1 2 4137 1,cw 0 8752 0 2 4152 1,cw 0 6697 2 2 4132 1,cw 0 5155 2 2 4129 1]
private def c_692 : List (List CovWitness) := [c_692_c0]
private def c_693_c0 : List CovWitness := [cw 2 4787 1 2 2139 1,cw 2 4952 1 2 2133 1,cw 0 8753 0 2 2135 1,cw 2 3402 1 2 2134 1,cw 2 2773 1 2 2138 1,cw 2 5210 1 2 2137 1,cw 2 2508 1 2 2136 1,cw 2 5717 1 2 2131 1,cw 2 2450 1 2 2141 1,cw 2 2335 1 2 2132 1,cw 2 5571 1 2 2143 1,cw 2 5166 1 2 2142 1,cw 2 2744 1 2 2130 1,cw 2 5127 1 2 2145 1,cw 2 2552 1 2 2144 1,cw 2 2023 1 2 2128 1,cw 2 2388 1 2 2151 1,cw 2 1974 1 2 2129 1,cw 0 5154 2 2 2120 1,cw 0 2778 2 2 2112 1,cw 0 2370 2 2 2111 1]
private def c_693 : List (List CovWitness) := [c_693_c0]
private def c_694_c0 : List CovWitness := [cw 0 8757 0 0 8774 0,cw 0 8718 2 2 7192 2,cw 0 8758 0 0 8822 0,cw 2 7196 2 0 8719 2,cw 0 8759 0 2 7300 2,cw 2 4144 2 0 8746 2,cw 0 8760 0 2 7344 2,cw 0 8761 0 2 7239 2,cw 0 8762 0 2 7260 2,cw 0 8763 0 2 8972 0,cw 0 8764 0 2 8977 0,cw 0 4216 1 0 8770 2,cw 0 4411 1 0 8790 2,cw 0 8765 0 0 8996 1,cw 0 8766 0 0 8998 1,cw 0 7873 2 0 8995 1,cw 0 8767 0 0 8997 1,cw 0 4082 1 0 8785 2,cw 0 8768 0 0 9000 1,cw 0 7270 2 2 7269 2,cw 0 8769 0 0 8999 1,cw 2 4754 2 2 7390 2]
private def c_694 : List (List CovWitness) := [c_694_c0]
private def c_695_c0 : List CovWitness := [cw 2 7194 2 0 8714 2,cw 0 8775 0 0 8780 2,cw 2 4142 2 0 8748 2,cw 0 8776 0 2 7346 2,cw 0 8777 0 2 7241 2,cw 0 4226 1 0 8951 1,cw 0 4413 1 0 8820 2,cw 2 8423 2 0 8659 2,cw 0 4083 1 0 8808 2,cw 2 8676 2 0 8675 2,cw 0 6787 2 2 6788 2,cw 2 2135 2 0 8753 2]
private def c_695 : List (List CovWitness) := [c_695_c0]
private def c_696_c0 : List CovWitness := [cw 0 8778 0 2 7355 2,cw 0 8779 0 2 7250 2,cw 0 8758 1 1 8822 2,cw 0 8780 0 1 8775 2,cw 2 4151 2 0 8738 2,cw 2 7205 2 0 8723 2,cw 0 8781 0 3 9041 0,cw 0 8782 0 1 8810 2,cw 0 6809 2 2 6810 2,cw 0 8783 0 1 9056 1,cw 0 8784 0 1 8806 2,cw 2 8734 2 0 8737 2]
private def c_696 : List (List CovWitness) := [c_696_c0]
private def c_697_c0 : List CovWitness := [cw 2 4135 2 2 7889 1,cw 0 8786 0 2 7352 2,cw 0 8787 0 2 7246 2,cw 0 8517 1 3 7892 1,cw 0 8494 1 2 7893 1,cw 0 8788 0 2 7895 1,cw 0 8535 1 3 7894 1,cw 2 8724 2 2 7891 1,cw 2 7867 1 2 7890 1,cw 0 8789 0 2 7896 1,cw 0 6731 2 2 6801 2]
private def c_697 : List (List CovWitness) := [c_697_c0]
private def c_698_c0 : List CovWitness := [cw 0 8793 0 0 8835 0,cw 0 8794 0 2 8865 0,cw 2 4141 2 0 8747 2,cw 2 3941 2 0 8698 2,cw 0 8795 0 2 7345 2,cw 0 8796 0 2 7240 2,cw 0 8797 0 2 7261 2,cw 0 4262 1 0 8940 1,cw 0 4218 1 0 8819 2,cw 0 4410 1 0 8771 2,cw 0 7767 2 2 6954 2,cw 0 8798 0 0 8941 1,cw 0 4105 1 0 8939 1,cw 0 6785 2 2 6786 2,cw 0 8799 0 0 8942 1,cw 0 8800 0 0 8807 2,cw 2 1803 2 0 8703 2]
private def c_698 : List (List CovWitness) := [c_698_c0]
private def c_699_c0 : List CovWitness := [cw 2 4138 2 0 8745 2,cw 0 8803 0 2 7340 2,cw 0 4085 1 0 8816 2,cw 2 1801 2 0 8704 2,cw 2 5628 2 2 7308 2,cw 0 693 2 2 873 2]
private def c_699 : List (List CovWitness) := [c_699_c0]
private def c_700_c0 : List CovWitness := [cw 2 4152 2 0 8752 2,cw 0 8804 0 3 7251 2,cw 0 8805 0 1 9009 0,cw 0 8806 0 0 8784 2,cw 2 8436 2 1 8666 2,cw 2 8736 2 0 8735 2,cw 2 8691 2 1 8690 2,cw 2 7295 1 2 7312 2,cw 0 8807 0 0 8800 2]
private def c_700 : List (List CovWitness) := [c_700_c0]
private def c_701_c0 : List CovWitness := [cw 2 4148 2 0 8751 2,cw 2 8015 1 2 7320 2,cw 0 8504 1 0 9013 0,cw 0 8809 0 2 7247 2,cw 0 8810 0 0 8782 2,cw 2 8432 2 0 8664 2,cw 2 8686 2 0 8685 2]
private def c_701 : List (List CovWitness) := [c_701_c0]
private def c_702_c0 : List CovWitness := [cw 0 8813 0 2 7339 2,cw 0 4217 1 0 8801 2,cw 2 8424 2 0 8661 2,cw 2 5632 2 2 7307 2]
private def c_702 : List (List CovWitness) := [c_702_c0]
private def c_703_c0 : List CovWitness := [cw 2 7933 1 2 7319 2,cw 2 7902 1 2 7228 2,cw 2 4149 2 0 8741 2,cw 0 8516 1 1 8802 2]
private def c_703 : List (List CovWitness) := [c_703_c0]
private def c_704_c0 : List CovWitness := [cw 2 4953 1 2 2876 1,cw 2 2758 1 2 2877 1,cw 2 2611 1 2 2879 1,cw 2 2495 1 2 2870 1,cw 2 2941 1 2 2874 1,cw 2 2860 1 2 2875 1,cw 2 3286 1 2 2873 1,cw 0 5540 2 2 2871 1]
private def c_704 : List (List CovWitness) := [c_704_c0]
private def c_705_c0 : List CovWitness := [cw 2 4788 1 2 2966 1,cw 2 2612 1 2 2967 1,cw 2 2949 1 2 2965 1,cw 2 3197 1 2 2968 1]
private def c_705 : List (List CovWitness) := [c_705_c0]
private def c_706_c0 : List CovWitness := [cw 2 7917 1 2 7318 2,cw 0 8817 0 2 9053 0]
private def c_706 : List (List CovWitness) := [c_706_c0]
private def c_707_c0 : List CovWitness := [cw 0 8818 0 0 5298 1,cw 0 5711 1 0 5297 1,cw 0 2346 1 0 5296 1,cw 0 5695 1 0 5295 1,cw 2 5611 2 0 5294 1,cw 0 5156 2 0 5293 1]
private def c_707 : List (List CovWitness) := [c_707_c0]
private def c_708_c0 : List CovWitness := [cw 0 8823 0 0 8836 0,cw 2 4140 2 0 8749 2,cw 2 3940 2 0 8699 2,cw 0 8824 0 2 7347 2,cw 0 8825 0 2 7242 2,cw 0 4421 1 0 8936 1,cw 2 8421 2 0 8660 2,cw 0 8826 0 0 8937 1,cw 2 8726 2 0 8728 2,cw 2 8673 2 0 8677 2]
private def c_708 : List (List CovWitness) := [c_708_c0]
private def c_709_c0 : List CovWitness := [cw 0 5411 1 0 5052 1,cw 2 4128 2 0 5047 1,cw 2 3912 2 0 5046 1,cw 0 5197 1 0 5060 1,cw 0 2466 1 0 5059 1,cw 0 5570 1 0 5061 1,cw 0 5160 1 0 5057 1,cw 0 5121 1 0 5053 1,cw 0 5066 1 0 5051 1,cw 0 5187 1 0 5062 1,cw 2 1782 2 0 5045 1,cw 0 1013 2 2 1025 2]
private def c_709 : List (List CovWitness) := [c_709_c0]
private def c_710_c0 : List CovWitness := [cw 0 8827 0 0 5413 1,cw 0 5086 1 0 5416 1,cw 0 5198 1 0 5414 1,cw 0 5710 1 0 5423 1,cw 0 2344 1 0 5415 1,cw 0 5559 1 0 5406 1,cw 0 5173 1 0 5417 1,cw 0 5139 1 0 5420 1,cw 0 5705 1 0 5419 1,cw 0 2024 1 0 5408 1,cw 0 5079 1 0 5422 1,cw 0 5177 1 0 5407 1,cw 0 1975 1 0 5421 1,cw 2 4723 2 0 5404 1]
private def c_710 : List (List CovWitness) := [c_710_c0]
private def c_711_c0 : List CovWitness := [cw 0 8837 0 2 8866 0,cw 2 3943 2 0 8697 2,cw 0 8838 0 2 7343 2,cw 0 8839 0 2 7238 2,cw 0 8840 0 2 8958 0,cw 0 8841 0 2 8973 0,cw 0 8842 0 2 7301 2,cw 0 4409 1 0 8754 2,cw 0 8805 2 0 9009 1,cw 0 8215 2 2 8216 2,cw 0 7874 2 0 9008 1,cw 0 8006 2 2 7288 2,cw 0 4104 1 0 9010 1,cw 0 7707 2 2 8349 2,cw 0 7271 2 2 7268 2,cw 0 8843 0 0 9011 1,cw 0 7281 2 2 7280 2,cw 0 6251 2 2 8251 2,cw 2 5636 2 2 7306 2]
private def c_711 : List (List CovWitness) := [c_711_c0]
private def c_712 : List (List CovWitness) := []
private def c_713 : List (List CovWitness) := []
private def c_714_c0 : List CovWitness := [cw 0 4526 1 3 8626 1,cw 2 8631 1 2 8624 1]
private def c_714 : List (List CovWitness) := [c_714_c0]
private def c_715 : List (List CovWitness) := []
private def c_716_c0 : List CovWitness := [cw 2 8072 1 2 8063 1,cw 2 8088 1 2 8061 1]
private def c_716 : List (List CovWitness) := [c_716_c0]
private def c_717 : List (List CovWitness) := []
private def c_718 : List (List CovWitness) := []
private def c_719_c0 : List CovWitness := [cw 2 4574 1 2 4523 1]
private def c_719 : List (List CovWitness) := [c_719_c0]
private def c_720_c0 : List CovWitness := [cw 2 8635 1 2 8632 1,cw 2 8415 2 2 8629 1,cw 2 6633 2 2 8628 1]
private def c_720 : List (List CovWitness) := [c_720_c0]
private def c_721 : List (List CovWitness) := []
private def c_722_c0 : List CovWitness := [cw 2 8090 1 2 8071 1,cw 2 7710 2 2 8069 1,cw 2 6627 2 2 8068 1]
private def c_722 : List (List CovWitness) := [c_722_c0]
private def c_723_c0 : List CovWitness := [cw 0 8644 2 2 8645 2]
private def c_723 : List (List CovWitness) := [c_723_c0]
private def c_724_c0 : List CovWitness := [cw 2 4594 1 2 4575 1]
private def c_724 : List (List CovWitness) := [c_724_c0]
private def c_725_c0 : List CovWitness := [cw 2 8638 1 2 8636 1]
private def c_725 : List (List CovWitness) := [c_725_c0]
private def c_726_c0 : List CovWitness := [cw 0 8646 2 2 8647 2]
private def c_726 : List (List CovWitness) := [c_726_c0]
private def c_727 : List (List CovWitness) := []
private def c_728 : List (List CovWitness) := []
private def c_729 : List (List CovWitness) := []
private def c_730 : List (List CovWitness) := []
private def c_731 : List (List CovWitness) := []
private def c_732 : List (List CovWitness) := []
private def c_733_c0 : List CovWitness := [cw 0 5852 2 2 5853 2,cw 0 6086 2 2 6092 2,cw 0 8185 2 2 8187 2]
private def c_733 : List (List CovWitness) := [c_733_c0]
private def c_734_c0 : List CovWitness := [cw 0 649 2 2 654 2,cw 0 6088 2 2 6093 2,cw 0 8648 2 2 8649 2]
private def c_734 : List (List CovWitness) := [c_734_c0]
private def c_735_c0 : List CovWitness := [cw 2 4080 1 2 4004 1]
private def c_735 : List (List CovWitness) := [c_735_c0]
private def c_736_c0 : List CovWitness := [cw 0 7738 2 2 8617 2]
private def c_736 : List (List CovWitness) := [c_736_c0]
private def c_737_c0 : List CovWitness := [cw 0 7730 2 2 7170 1]
private def c_737 : List (List CovWitness) := [c_737_c0]
private def c_738_c0 : List CovWitness := [cw 0 7732 2 2 7833 1]
private def c_738 : List (List CovWitness) := [c_738_c0]
private def c_739_c0 : List CovWitness := [cw 0 5556 1 0 5539 1,cw 0 5741 1 0 5536 1]
private def c_739 : List (List CovWitness) := [c_739_c0]
private def c_740_c0 : List CovWitness := [cw 0 7747 2 2 8616 2,cw 0 7635 2 2 7638 2]
private def c_740 : List (List CovWitness) := [c_740_c0]
private def c_741_c0 : List CovWitness := [cw 0 7745 2 2 8615 2]
private def c_741 : List (List CovWitness) := [c_741_c0]
private def c_742_c0 : List CovWitness := [cw 0 5854 2 2 5855 2,cw 0 8186 2 2 8188 2]
private def c_742 : List (List CovWitness) := [c_742_c0]
private def c_743_c0 : List CovWitness := [cw 0 6094 2 2 6095 2]
private def c_743 : List (List CovWitness) := [c_743_c0]
private def c_744 : List (List CovWitness) := []
private def c_745_c0 : List CovWitness := [cw 0 7315 1 1 7359 1,cw 0 7244 1 0 7362 1,cw 0 8844 0 0 7363 1,cw 0 5984 2 2 5985 2,cw 0 8845 0 0 7364 1]
private def c_745 : List (List CovWitness) := [c_745_c0]
private def c_746_c0 : List CovWitness := [cw 2 7566 2 0 7565 2]
private def c_746 : List (List CovWitness) := [c_746_c0]
private def c_747_c0 : List CovWitness := [cw 2 4775 1 2 4847 1]
private def c_747 : List (List CovWitness) := [c_747_c0]
private def c_748_c0 : List CovWitness := [cw 0 8336 1 1 7091 1,cw 0 7151 1 0 7092 1]
private def c_748 : List (List CovWitness) := [c_748_c0]
private def c_749_c0 : List CovWitness := [cw 0 7429 1 2 8848 1,cw 0 8848 0 2 7429 2]
private def c_749 : List (List CovWitness) := [c_749_c0]
private def c_750_c0 : List CovWitness := [cw 0 8849 0 2 7430 1]
private def c_750 : List (List CovWitness) := [c_750_c0]
private def c_751_c0 : List CovWitness := [cw 2 8339 1 2 7428 2,cw 2 7154 1 3 8337 1,cw 2 7163 1 3 8338 1]
private def c_751 : List (List CovWitness) := [c_751_c0]
private def c_752_c0 : List CovWitness := [cw 2 7443 1 0 8853 0,cw 2 7445 2 0 8852 2]
private def c_752 : List (List CovWitness) := [c_752_c0]
private def c_753_c0 : List CovWitness := [cw 0 7153 1 0 7165 1,cw 0 7138 1 0 7166 1]
private def c_753 : List (List CovWitness) := [c_753_c0]
private def c_754_c0 : List CovWitness := [cw 0 7444 1 2 8850 1,cw 0 7449 1 2 8851 1,cw 0 8850 0 2 7444 2,cw 0 8851 0 2 7449 2,cw 0 7452 2 2 7451 2]
private def c_754 : List (List CovWitness) := [c_754_c0]
private def c_755 : List (List CovWitness) := []
private def c_756_c0 : List CovWitness := [cw 2 7155 1 3 8341 1,cw 2 7131 1 3 8340 1,cw 2 7137 1 3 8342 1]
private def c_756 : List (List CovWitness) := [c_756_c0]
private def c_757_c0 : List CovWitness := [cw 0 7129 1 0 7150 1,cw 0 5982 2 2 5981 2]
private def c_757 : List (List CovWitness) := [c_757_c0]
private def c_758 : List (List CovWitness) := []
private def c_759 : List (List CovWitness) := []
private def c_760_c0 : List CovWitness := [cw 0 8849 2 2 7430 2,cw 0 7440 2 2 7436 2]
private def c_760 : List (List CovWitness) := [c_760_c0]
private def c_761_c0 : List CovWitness := [cw 0 6101 2 2 6098 2]
private def c_761 : List (List CovWitness) := [c_761_c0]
private def c_762 : List (List CovWitness) := []
private def c_763 : List (List CovWitness) := []
private def c_764 : List (List CovWitness) := []
private def c_765 : List (List CovWitness) := []
private def c_766_c0 : List CovWitness := [cw 0 3620 1 0 3612 1]
private def c_766 : List (List CovWitness) := [c_766_c0]
private def c_767_c0 : List CovWitness := [cw 0 5959 2 2 6142 2]
private def c_767 : List (List CovWitness) := [c_767_c0]
private def c_768 : List (List CovWitness) := []
private def c_769 : List (List CovWitness) := []
private def c_770_c0 : List CovWitness := [cw 2 647 2 0 645 2]
private def c_770 : List (List CovWitness) := [c_770_c0]
private def c_771_c0 : List CovWitness := [cw 2 154 2 0 152 2,cw 0 4608 1 0 4621 1]
private def c_771 : List (List CovWitness) := [c_771_c0]
private def c_772_c0 : List CovWitness := [cw 2 557 2 0 555 2,cw 2 5843 2 0 5842 2]
private def c_772 : List (List CovWitness) := [c_772_c0]
private def c_773_c0 : List CovWitness := [cw 2 431 2 0 428 2,cw 2 5812 2 0 5809 2,cw 0 8095 1 0 8092 1]
private def c_773 : List (List CovWitness) := [c_773_c0]
private def c_774_c0 : List CovWitness := [cw 2 495 2 0 492 2,cw 2 5840 2 0 5839 2]
private def c_774 : List (List CovWitness) := [c_774_c0]
private def c_775_c0 : List CovWitness := [cw 2 278 2 0 276 2,cw 2 5787 2 0 5786 2,cw 0 7336 1 1 6828 1]
private def c_775 : List (List CovWitness) := [c_775_c0]
private def c_776_c0 : List CovWitness := [cw 2 286 2 0 284 2]
private def c_776 : List (List CovWitness) := [c_776_c0]
private def c_777_c0 : List CovWitness := [cw 0 7335 1 1 6923 1]
private def c_777 : List (List CovWitness) := [c_777_c0]
private def c_778_c0 : List CovWitness := [cw 2 8112 1 2 8118 1]
private def c_778 : List (List CovWitness) := [c_778_c0]
private def c_779_c0 : List CovWitness := [cw 2 646 2 0 769 2]
private def c_779 : List (List CovWitness) := [c_779_c0]
private def c_780_c0 : List CovWitness := [cw 0 4483 1 0 4620 1,cw 2 153 2 0 151 2]
private def c_780 : List (List CovWitness) := [c_780_c0]
private def c_781_c0 : List CovWitness := [cw 2 556 2 0 554 2]
private def c_781 : List (List CovWitness) := [c_781_c0]
private def c_782_c0 : List CovWitness := [cw 2 8478 1 1 8082 1,cw 0 8854 0 0 7680 2,cw 2 429 2 0 427 2,cw 0 8855 0 0 8083 1,cw 0 8093 1 2 4625 2]
private def c_782 : List (List CovWitness) := [c_782_c0]
private def c_783 : List (List CovWitness) := []
private def c_784_c0 : List CovWitness := [cw 0 8856 0 1 8479 1,cw 2 493 2 0 491 2,cw 0 8469 1 0 8477 1]
private def c_784 : List (List CovWitness) := [c_784_c0]
private def c_785_c0 : List CovWitness := [cw 2 598 2 0 597 2]
private def c_785 : List (List CovWitness) := [c_785_c0]
private def c_786_c0 : List CovWitness := [cw 2 653 2 0 652 2]
private def c_786 : List (List CovWitness) := [c_786_c0]
private def c_787_c0 : List CovWitness := [cw 2 435 2 0 436 2]
private def c_787 : List (List CovWitness) := [c_787_c0]
private def c_788_c0 : List CovWitness := [cw 2 7575 2 0 7574 2]
private def c_788 : List (List CovWitness) := [c_788_c0]
private def c_789_c0 : List CovWitness := [cw 2 138 2 0 137 2,cw 0 4030 1 0 4481 1,cw 0 4064 1 0 4482 1]
private def c_789 : List (List CovWitness) := [c_789_c0]
private def c_790_c0 : List CovWitness := [cw 2 7629 2 0 7630 2,cw 2 7666 2 0 7667 2]
private def c_790 : List (List CovWitness) := [c_790_c0]
private def c_791_c0 : List CovWitness := [cw 2 786 2 0 785 2,cw 2 7671 2 0 7672 2,cw 2 6179 2 0 7651 2]
private def c_791 : List (List CovWitness) := [c_791_c0]
private def c_792_c0 : List CovWitness := [cw 2 829 2 0 828 2,cw 2 7645 2 0 7646 2,cw 2 7673 2 0 7674 2,cw 2 6180 2 0 7653 2]
private def c_792 : List (List CovWitness) := [c_792_c0]
private def c_793_c0 : List CovWitness := [cw 0 4087 1 0 4200 1]
private def c_793 : List (List CovWitness) := [c_793_c0]
private def c_794_c0 : List CovWitness := [cw 0 8479 2 0 8856 2]
private def c_794 : List (List CovWitness) := [c_794_c0]
private def c_795_c0 : List CovWitness := [cw 0 2027 1 0 2315 1]
private def c_795 : List (List CovWitness) := [c_795_c0]
private def c_796_c0 : List CovWitness := [cw 2 369 2 0 841 2]
private def c_796 : List (List CovWitness) := [c_796_c0]
private def c_797_c0 : List CovWitness := [cw 2 277 2 0 275 2,cw 0 7337 1 1 6827 1]
private def c_797 : List (List CovWitness) := [c_797_c0]
private def c_798_c0 : List CovWitness := [cw 2 285 2 0 283 2,cw 0 6900 1 0 6878 1]
private def c_798 : List (List CovWitness) := [c_798_c0]
private def c_799_c0 : List CovWitness := [cw 0 5557 1 0 4648 1,cw 0 5745 1 0 4649 1]
private def c_799 : List (List CovWitness) := [c_799_c0]
private def c_800 : List (List CovWitness) := []
private def c_801 : List (List CovWitness) := []
private def c_802 : List (List CovWitness) := []
private def c_803 : List (List CovWitness) := []
private def c_804 : List (List CovWitness) := []
private def c_805 : List (List CovWitness) := []
private def c_806 : List (List CovWitness) := []
private def c_807 : List (List CovWitness) := []
private def c_808 : List (List CovWitness) := []
private def c_809 : List (List CovWitness) := []
private def c_810 : List (List CovWitness) := []
private def c_811_c0 : List CovWitness := [cw 0 4054 1 0 4474 1]
private def c_811 : List (List CovWitness) := [c_811_c0]
private def c_812 : List (List CovWitness) := []
private def c_813_c0 : List CovWitness := [cw 2 7652 2 0 6181 2,cw 2 6166 2 0 6167 2]
private def c_813 : List (List CovWitness) := [c_813_c0]
private def c_814 : List (List CovWitness) := []
private def c_815 : List (List CovWitness) := []
private def c_816 : List (List CovWitness) := []
private def c_817_c0 : List CovWitness := [cw 0 7338 1 1 6826 1]
private def c_817 : List (List CovWitness) := [c_817_c0]
private def c_818 : List (List CovWitness) := []
private def c_819 : List (List CovWitness) := []
private def c_820 : List (List CovWitness) := []
private def c_821 : List (List CovWitness) := []
private def c_822_c0 : List CovWitness := [cw 0 8867 0 0 4220 2,cw 0 8868 0 2 8869 1,cw 0 4259 2 2 8859 1,cw 0 4219 2 2 8858 1,cw 0 4414 2 2 8860 1,cw 2 4220 1 2 8867 1,cw 0 7237 2 2 8861 1,cw 0 8497 2 2 8864 1,cw 2 4244 1 2 8863 1,cw 2 4091 1 2 8862 1,cw 0 8794 2 2 8865 1,cw 0 8837 2 2 8866 1,cw 0 3390 2 2 8857 1,cw 0 5675 2 0 4458 2,cw 0 5343 2 0 4365 2,cw 0 5428 2 0 4386 2,cw 0 8869 0 2 8868 1,cw 2 4166 2 0 4177 2]
private def c_822 : List (List CovWitness) := [c_822_c0]
private def c_823_c0 : List CovWitness := [cw 0 7901 1 0 4400 2,cw 0 4213 2 0 7931 1,cw 2 8519 1 1 7939 1,cw 0 4402 2 0 7932 1,cw 0 7973 1 0 7938 1,cw 0 7851 1 0 7941 1,cw 0 7951 2 1 7934 1,cw 0 8872 0 0 7940 1]
private def c_823 : List (List CovWitness) := [c_823_c0]
private def c_824_c0 : List CovWitness := [cw 0 7949 1 0 4403 2,cw 0 7914 1 0 4212 2,cw 2 8498 1 0 7909 1,cw 0 4211 2 0 7900 1,cw 0 7844 1 0 7903 1,cw 0 7911 1 0 3858 2,cw 0 8812 2 0 7908 1,cw 0 5663 2 0 4466 2,cw 0 5426 2 0 4385 2]
private def c_824 : List (List CovWitness) := [c_824_c0]
private def c_825_c0 : List CovWitness := [cw 0 8056 1 0 7954 1,cw 0 7916 1 0 4401 2,cw 2 8503 1 0 7953 1,cw 0 7845 1 0 7950 1,cw 0 400 2 2 827 2,cw 0 5666 2 0 4468 2]
private def c_825 : List (List CovWitness) := [c_825_c0]
private def c_826_c0 : List CovWitness := [cw 2 7340 1 0 8803 1,cw 0 4217 2 0 8801 1,cw 0 8516 2 0 8802 1,cw 0 8816 1 0 4085 2,cw 0 614 2 2 782 2]
private def c_826 : List (List CovWitness) := [c_826_c0]
private def c_827_c0 : List CovWitness := [cw 0 8877 0 2 8879 1,cw 0 8878 0 0 4420 2,cw 2 4420 1 2 8878 1,cw 2 4098 1 2 8876 1,cw 0 5676 2 0 4460 2,cw 0 695 2 2 875 2,cw 0 8879 0 2 8877 1]
private def c_827 : List (List CovWitness) := [c_827_c0]
private def c_828 : List (List CovWitness) := []
private def c_829_c0 : List CovWitness := [cw 0 7857 1 0 4399 2,cw 2 8541 1 1 8051 1,cw 0 7915 1 0 4280 2,cw 2 3990 2 1 3991 2,cw 2 8499 1 0 8052 1,cw 0 8881 0 0 8053 1,cw 2 8742 2 0 4150 2,cw 0 7835 1 0 3857 2,cw 0 8882 0 0 4339 2,cw 0 8883 0 0 4108 2,cw 0 7919 2 1 8047 1,cw 0 8884 0 0 4334 2,cw 0 7970 2 1 8048 1,cw 2 5518 2 1 8046 1,cw 0 4707 2 0 4313 2]
private def c_829 : List (List CovWitness) := [c_829_c0]
private def c_830_c0 : List CovWitness := [cw 0 4794 1 0 7342 1,cw 0 7391 1 1 7341 1,cw 2 8824 1 0 7347 1,cw 2 8795 1 0 7345 1,cw 2 8776 1 0 7346 1,cw 2 8813 1 0 7339 1,cw 0 8886 0 0 7348 1,cw 0 8887 0 0 7349 1,cw 2 8760 1 0 7344 1,cw 2 8838 1 0 7343 1,cw 0 7224 1 1 4395 2,cw 2 8740 2 1 4154 2,cw 0 8888 0 0 7350 1,cw 0 8821 2 0 7332 1,cw 0 8791 2 0 7331 1,cw 0 8015 2 0 7320 1,cw 0 7933 2 0 7319 1,cw 0 8036 2 0 7321 1,cw 0 8889 0 1 4113 2,cw 0 6154 2 1 7310 1,cw 2 8778 1 0 7355 1,cw 0 7295 2 0 7312 1,cw 0 8890 0 0 7356 1,cw 0 7255 2 0 7311 1,cw 0 7917 2 0 7318 1,cw 0 8891 0 0 7357 1,cw 2 4161 2 1 4176 2,cw 2 2178 2 1 4186 2]
private def c_830 : List (List CovWitness) := [c_830_c0]
private def c_831_c0 : List CovWitness := [cw 0 8896 0 2 8896 0,cw 0 8896 2 2 8896 1,cw 0 8897 0 0 4415 2,cw 0 8898 0 2 8899 1,cw 0 8899 0 2 8898 1,cw 2 4282 1 2 8900 1,cw 0 8900 0 0 4282 2,cw 2 4415 1 2 8897 1,cw 0 8901 0 0 4321 2,cw 2 4321 1 2 8901 1,cw 2 4092 1 2 8893 1,cw 2 4331 1 2 8895 1,cw 2 8877 2 0 8879 2,cw 2 4301 1 2 8894 1,cw 0 4708 2 0 4311 2,cw 0 4793 2 2 8892 1]
private def c_831 : List (List CovWitness) := [c_831_c0]
private def c_832_c0 : List CovWitness := [cw 0 8892 2 2 4793 1,cw 2 4934 1 0 4389 2,cw 0 8903 0 0 4233 2,cw 2 3393 1 2 4797 1,cw 2 2623 1 2 4792 1,cw 2 2501 1 2 4798 1,cw 2 2838 1 2 4791 1,cw 2 2461 1 2 4796 1,cw 2 2351 1 2 4795 1,cw 2 3008 1 2 4799 1,cw 0 8904 0 0 4283 2,cw 2 3016 1 0 3989 2,cw 2 5541 1 0 3914 2,cw 2 2740 1 2 4789 1,cw 2 3215 1 2 4800 1,cw 2 2547 1 2 4802 1,cw 2 2813 1 2 4783 1,cw 2 2951 1 2 4778 1,cw 2 2861 1 2 4780 1,cw 2 2033 1 2 4777 1,cw 0 8905 0 0 4303 2,cw 2 3279 1 2 4782 1,cw 2 2518 1 2 4804 1,cw 2 2795 1 2 4773 1,cw 2 2378 1 2 4803 1,cw 2 1979 1 2 4772 1,cw 0 5424 2 0 4387 2,cw 2 3038 1 2 4765 1,cw 2 3189 1 2 4779 1,cw 0 2828 2 2 4763 1,cw 0 3377 2 2 4764 1]
private def c_832 : List (List CovWitness) := [c_832_c0]
private def c_833 : List (List CovWitness) := []
private def c_834_c0 : List CovWitness := [cw 0 704 2 2 705 2]
private def c_834 : List (List CovWitness) := [c_834_c0]
private def c_835 : List (List CovWitness) := []
private def c_836_c0 : List CovWitness := [cw 0 7861 2 2 8847 1,cw 0 7236 2 2 8846 1]
private def c_836 : List (List CovWitness) := [c_836_c0]
private def c_837_c0 : List CovWitness := [cw 0 7227 2 2 7419 1]
private def c_837 : List (List CovWitness) := [c_837_c0]
private def c_838_c0 : List CovWitness := [cw 0 7858 2 2 8111 1,cw 0 7230 2 2 8109 1]
private def c_838 : List (List CovWitness) := [c_838_c0]
private def c_839_c0 : List CovWitness := [cw 0 8034 1 0 4406 2,cw 0 5766 1 1 7863 1,cw 0 8906 0 0 4227 2,cw 2 8521 1 1 7862 1,cw 2 8847 2 0 7861 1,cw 0 8907 0 0 4323 2,cw 2 1076 2 0 1264 2,cw 2 8536 1 1 7864 1,cw 2 8111 2 0 7858 1,cw 0 8908 0 0 4302 2,cw 2 389 2 0 826 2,cw 2 8530 1 1 7865 1,cw 0 3385 2 1 7856 1,cw 0 2759 2 1 7855 1]
private def c_839 : List (List CovWitness) := [c_839_c0]
private def c_840_c0 : List CovWitness := [cw 0 8910 0 0 4416 2,cw 0 8911 0 0 4221 2,cw 0 8912 0 0 4260 2,cw 2 8868 2 0 8869 2,cw 2 4260 1 2 8912 1,cw 2 4221 1 2 8911 1,cw 2 4416 1 2 8910 1,cw 2 4093 1 2 8909 1,cw 0 8913 0 2 8914 1,cw 0 8914 0 2 8913 1,cw 0 5678 2 0 4456 2]
private def c_840 : List (List CovWitness) := [c_840_c0]
private def c_841_c0 : List CovWitness := [cw 0 8917 0 0 4429 2,cw 2 3394 1 2 4960 1,cw 2 2767 1 2 4957 1,cw 2 5083 1 0 4204 2,cw 2 5192 1 0 4251 2,cw 2 2624 1 2 4962 1,cw 2 2498 1 2 4956 1,cw 2 5723 1 2 4961 1,cw 2 2462 1 2 4959 1,cw 2 2352 1 2 4958 1,cw 0 8918 0 2 4973 1,cw 2 5564 1 2 4940 1,cw 2 2742 1 2 4963 1,cw 2 5731 1 2 4955 1,cw 2 2639 1 2 4964 1,cw 2 5116 1 0 4237 2,cw 2 2542 1 2 4943 1,cw 2 2816 1 2 4967 1,cw 2 2952 1 2 4944 1,cw 2 2862 1 2 4941 1,cw 2 5744 1 2 4948 1,cw 2 2034 1 2 4946 1,cw 0 8919 0 0 4293 2,cw 2 5081 1 2 4972 1,cw 2 2789 1 2 4971 1,cw 2 2379 1 2 4970 1,cw 0 5303 2 0 4350 2,cw 0 5654 2 0 4472 2,cw 2 3245 1 2 4933 1,cw 2 3190 1 2 4945 1,cw 0 3378 2 2 4932 1,cw 0 2755 2 2 4931 1,cw 2 2170 2 0 4185 2,cw 0 2484 2 2 4930 1]
private def c_841 : List (List CovWitness) := [c_841_c0]
private def c_842_c0 : List CovWitness := [cw 0 8920 0 0 4423 2,cw 0 8012 1 0 4255 2,cw 0 8921 0 0 4228 2,cw 2 8522 1 1 8040 1,cw 0 7321 2 0 8036 1,cw 0 7943 1 0 4136 2,cw 0 8492 2 0 8037 1,cw 0 8833 2 0 8039 1,cw 2 416 2 0 390 2,cw 0 8922 0 0 8041 1,cw 0 2493 2 1 8033 1]
private def c_842 : List (List CovWitness) := [c_842_c0]
private def c_843_c0 : List CovWitness := [cw 2 8797 1 0 7261 1,cw 0 8923 0 1 4426 2,cw 0 8924 0 1 4231 2,cw 2 8762 1 0 7260 1,cw 0 4396 2 1 7253 1,cw 0 7311 2 1 7255 1,cw 2 8739 2 1 4153 2,cw 0 8925 0 1 4116 2,cw 0 8488 2 1 7256 1,cw 0 8926 0 0 7263 1,cw 0 8927 0 0 7262 1,cw 0 8830 2 1 7259 1,cw 0 7292 1 1 4254 2]
private def c_843 : List (List CovWitness) := [c_843_c0]
private def c_844_c0 : List CovWitness := [cw 0 8928 0 0 4222 2,cw 0 8929 0 0 4261 2,cw 2 4261 1 2 8929 1,cw 2 4222 1 2 8928 1,cw 0 8930 0 0 4094 2,cw 2 4094 1 2 8930 1,cw 0 8931 0 2 8932 1,cw 0 8932 0 2 8931 1,cw 0 716 2 2 717 2]
private def c_844 : List (List CovWitness) := [c_844_c0]
private def c_845_c0 : List CovWitness := [cw 2 3390 1 0 8857 2,cw 2 5084 1 0 4390 2,cw 2 5191 1 0 4205 2,cw 2 2463 1 0 8969 2,cw 2 2353 1 0 8955 2,cw 2 5569 1 0 9017 2,cw 2 5155 1 0 4129 2,cw 2 5115 1 0 4046 2,cw 2 2035 1 0 8947 2,cw 2 5188 1 0 9059 0,cw 2 1977 1 0 8943 2,cw 0 883 2 2 895 2,cw 2 2650 1 0 9006 2,cw 0 2511 2 0 8983 2,cw 0 2627 2 0 8981 2,cw 2 1872 2 0 3971 2]
private def c_845 : List (List CovWitness) := [c_845_c0]
private def c_846_c0 : List CovWitness := [cw 0 8933 0 0 4417 2,cw 0 8934 0 0 4223 2,cw 2 4223 1 2 8934 1,cw 2 4417 1 2 8933 1,cw 2 1214 2 0 1221 2,cw 0 8935 0 0 4096 2,cw 2 4096 1 2 8935 1,cw 2 718 2 0 725 2]
private def c_846 : List (List CovWitness) := [c_846_c0]
private def c_847_c0 : List CovWitness := [cw 0 4218 2 0 8819 1,cw 0 4413 2 0 8820 1,cw 0 8936 0 0 4421 2,cw 2 7242 1 1 8825 1,cw 0 7332 2 0 8821 1,cw 2 1178 2 0 1175 2,cw 0 8937 0 1 8826 1,cw 0 8758 2 0 8822 1,cw 2 620 2 0 615 2,cw 0 8836 2 0 8823 1]
private def c_847 : List (List CovWitness) := [c_847_c0]
private def c_848_c0 : List CovWitness := [cw 0 2483 1 0 3396 1,cw 0 2826 1 0 3395 1,cw 0 2465 1 0 3375 1,cw 0 2356 1 0 3376 1,cw 0 5567 1 0 3397 1,cw 0 2739 1 0 3384 1,cw 0 3447 1 0 3382 1,cw 0 5128 1 0 3386 1,cw 0 2527 1 0 3401 1,cw 2 964 2 0 946 2,cw 2 86 2 0 57 2,cw 0 2380 1 0 3389 1,cw 2 5706 2 0 3381 1,cw 2 4932 2 0 3378 1,cw 2 2166 2 0 3370 1,cw 0 2751 2 0 3374 1,cw 2 4764 2 0 3377 1]
private def c_848 : List (List CovWitness) := [c_848_c0]
private def c_849_c0 : List CovWitness := [cw 0 2604 1 0 2770 1,cw 0 2502 1 0 2752 1,cw 0 2842 1 0 2753 1,cw 0 5563 1 0 2765 1,cw 0 2545 1 0 2764 1,cw 2 945 2 0 951 2,cw 0 2865 1 0 2763 1,cw 2 56 2 0 80 2,cw 0 8938 0 0 2775 1,cw 2 4931 2 0 2755 1,cw 2 5082 2 0 2756 1]
private def c_849 : List (List CovWitness) := [c_849_c0]
private def c_850_c0 : List CovWitness := [cw 2 5193 1 0 4391 2,cw 2 2354 1 2 5090 1,cw 2 1015 2 0 1016 2,cw 2 2038 1 2 5091 1,cw 2 181 2 0 180 2,cw 2 4768 2 2 5085 1,cw 0 2756 2 2 5082 1]
private def c_850 : List (List CovWitness) := [c_850_c0]
private def c_851_c0 : List CovWitness := [cw 0 4394 2 2 5762 1,cw 0 8532 1 2 5764 1,cw 0 8512 1 2 5765 1]
private def c_851 : List (List CovWitness) := [c_851_c0]
private def c_852_c0 : List CovWitness := [cw 0 8771 1 0 4410 2,cw 2 8865 2 1 8794 1,cw 0 8940 0 0 4262 2,cw 0 4411 2 0 8790 1,cw 2 7240 1 1 8796 1,cw 2 8743 2 0 4146 2,cw 0 7331 2 0 8791 1,cw 0 8495 2 0 8792 1,cw 0 8941 0 1 8798 1,cw 2 613 2 0 609 2,cw 0 8807 1 0 8800 1,cw 0 8835 2 0 8793 1,cw 0 8942 0 1 8799 1]
private def c_852 : List (List CovWitness) := [c_852_c0]
private def c_853_c0 : List CovWitness := [cw 0 8944 0 0 4427 2,cw 0 8945 0 1 4265 2,cw 2 8763 1 1 8972 2,cw 2 8840 1 1 8958 2,cw 0 4230 2 0 9001 2,cw 0 7249 2 0 9021 2,cw 2 1291 2 0 1296 2,cw 0 8946 0 1 4115 2,cw 0 8027 2 1 8968 2,cw 0 8527 2 0 8993 2,cw 2 848 2 0 847 2,cw 0 7304 2 3 9058 1,cw 0 8768 2 0 9000 2,cw 0 7291 1 0 4208 2,cw 2 8913 2 0 8914 2,cw 2 4969 2 0 8915 2]
private def c_853 : List (List CovWitness) := [c_853_c0]
private def c_854_c0 : List CovWitness := [cw 0 8011 1 0 4214 2,cw 2 8523 1 1 8971 2,cw 2 8500 1 0 8957 2,cw 0 8949 0 0 4263 2,cw 0 7245 2 0 9020 2,cw 0 7942 1 0 3926 2,cw 0 8950 0 0 4109 2,cw 0 8025 2 1 8966 2,cw 0 8766 2 0 8998 2,cw 0 7874 1 0 9008 2,cw 2 808 2 0 807 2]
private def c_854 : List (List CovWitness) := [c_854_c0]
private def c_855_c0 : List CovWitness := [cw 2 5707 1 0 4252 2,cw 2 2458 1 2 5208 1,cw 2 2355 1 2 5209 1,cw 2 5164 1 2 5199 1,cw 2 5308 1 0 4130 2,cw 2 5130 1 2 5203 1,cw 2 5688 1 0 4238 2,cw 2 2036 1 2 5201 1,cw 2 5074 1 2 5207 1,cw 2 187 2 0 186 2,cw 0 2328 2 2 5189 1,cw 2 4157 2 0 4158 2,cw 2 4936 2 2 5194 1,cw 0 2607 2 2 5190 1]
private def c_855 : List (List CovWitness) := [c_855_c0]
private def c_856_c0 : List CovWitness := [cw 0 8951 0 0 4226 2,cw 0 4216 2 0 8770 1,cw 2 7241 1 1 8777 1,cw 2 8695 2 0 3945 2,cw 0 7234 2 0 8772 1,cw 0 8808 1 0 4083 2,cw 0 8019 2 1 8773 1,cw 0 8780 1 0 8775 1,cw 2 608 2 0 778 2,cw 0 8757 2 0 8774 1]
private def c_856 : List (List CovWitness) := [c_856_c0]
private def c_857_c0 : List CovWitness := [cw 0 8952 0 1 4232 2,cw 2 8764 1 1 8977 2,cw 2 8841 1 1 8973 2,cw 0 4264 2 0 8989 2,cw 0 7262 2 0 8927 2,cw 0 7356 2 0 8890 2,cw 0 7216 1 0 8948 2,cw 0 8507 2 0 9015 2,cw 2 1294 2 1 1293 2,cw 0 8953 0 1 9025 2,cw 0 8843 2 0 9011 2,cw 2 852 2 1 856 2,cw 0 8954 0 1 8986 2,cw 0 8799 2 0 8942 2,cw 0 7293 1 0 4397 2,cw 2 8931 2 0 8932 2]
private def c_857 : List (List CovWitness) := [c_857_c0]
private def c_858_c0 : List CovWitness := [cw 0 8959 0 0 4418 2,cw 0 8960 0 0 4224 2,cw 2 4259 1 0 8859 2,cw 2 4224 1 2 8960 1,cw 2 4418 1 2 8959 1,cw 2 8750 2 0 4143 2,cw 0 8500 2 2 8957 1,cw 2 1222 2 0 1231 2,cw 0 8961 0 0 4246 2,cw 2 4246 1 2 8961 1,cw 2 4095 1 2 8956 1,cw 0 8840 2 2 8958 1,cw 2 730 2 0 729 2,cw 0 8962 0 2 8963 1,cw 0 8963 0 2 8962 1,cw 0 2353 2 2 8955 1,cw 2 4169 2 0 4170 2]
private def c_858 : List (List CovWitness) := [c_858_c0]
private def c_859_c0 : List CovWitness := [cw 0 4405 2 0 8013 1,cw 2 8518 1 1 8022 1,cw 2 8502 1 0 8023 1,cw 0 8967 0 0 4424 2,cw 0 8968 0 0 8027 1,cw 0 7229 2 0 8014 1,cw 0 7848 1 0 8026 1,cw 0 8491 2 0 8017 1,cw 0 7935 2 1 8016 1,cw 0 8773 2 0 8019 1,cw 0 7870 1 0 8020 1,cw 0 8832 2 0 8021 1,cw 0 8756 2 0 8018 1]
private def c_859 : List (List CovWitness) := [c_859_c0]

def covShard06 : List (Nat × List (List CovWitness)) := [
  (655,c_655),
  (656,c_656),
  (657,c_657),
  (658,c_658),
  (659,c_659),
  (660,c_660),
  (661,c_661),
  (662,c_662),
  (663,c_663),
  (664,c_664),
  (665,c_665),
  (666,c_666),
  (667,c_667),
  (668,c_668),
  (669,c_669),
  (670,c_670),
  (671,c_671),
  (672,c_672),
  (673,c_673),
  (674,c_674),
  (675,c_675),
  (676,c_676),
  (677,c_677),
  (678,c_678),
  (679,c_679),
  (680,c_680),
  (681,c_681),
  (682,c_682),
  (683,c_683),
  (684,c_684),
  (685,c_685),
  (686,c_686),
  (687,c_687),
  (688,c_688),
  (689,c_689),
  (690,c_690),
  (691,c_691),
  (692,c_692),
  (693,c_693),
  (694,c_694),
  (695,c_695),
  (696,c_696),
  (697,c_697),
  (698,c_698),
  (699,c_699),
  (700,c_700),
  (701,c_701),
  (702,c_702),
  (703,c_703),
  (704,c_704),
  (705,c_705),
  (706,c_706),
  (707,c_707),
  (708,c_708),
  (709,c_709),
  (710,c_710),
  (711,c_711),
  (712,c_712),
  (713,c_713),
  (714,c_714),
  (715,c_715),
  (716,c_716),
  (717,c_717),
  (718,c_718),
  (719,c_719),
  (720,c_720),
  (721,c_721),
  (722,c_722),
  (723,c_723),
  (724,c_724),
  (725,c_725),
  (726,c_726),
  (727,c_727),
  (728,c_728),
  (729,c_729),
  (730,c_730),
  (731,c_731),
  (732,c_732),
  (733,c_733),
  (734,c_734),
  (735,c_735),
  (736,c_736),
  (737,c_737),
  (738,c_738),
  (739,c_739),
  (740,c_740),
  (741,c_741),
  (742,c_742),
  (743,c_743),
  (744,c_744),
  (745,c_745),
  (746,c_746),
  (747,c_747),
  (748,c_748),
  (749,c_749),
  (750,c_750),
  (751,c_751),
  (752,c_752),
  (753,c_753),
  (754,c_754),
  (755,c_755),
  (756,c_756),
  (757,c_757),
  (758,c_758),
  (759,c_759),
  (760,c_760),
  (761,c_761),
  (762,c_762),
  (763,c_763),
  (764,c_764),
  (765,c_765),
  (766,c_766),
  (767,c_767),
  (768,c_768),
  (769,c_769),
  (770,c_770),
  (771,c_771),
  (772,c_772),
  (773,c_773),
  (774,c_774),
  (775,c_775),
  (776,c_776),
  (777,c_777),
  (778,c_778),
  (779,c_779),
  (780,c_780),
  (781,c_781),
  (782,c_782),
  (783,c_783),
  (784,c_784),
  (785,c_785),
  (786,c_786),
  (787,c_787),
  (788,c_788),
  (789,c_789),
  (790,c_790),
  (791,c_791),
  (792,c_792),
  (793,c_793),
  (794,c_794),
  (795,c_795),
  (796,c_796),
  (797,c_797),
  (798,c_798),
  (799,c_799),
  (800,c_800),
  (801,c_801),
  (802,c_802),
  (803,c_803),
  (804,c_804),
  (805,c_805),
  (806,c_806),
  (807,c_807),
  (808,c_808),
  (809,c_809),
  (810,c_810),
  (811,c_811),
  (812,c_812),
  (813,c_813),
  (814,c_814),
  (815,c_815),
  (816,c_816),
  (817,c_817),
  (818,c_818),
  (819,c_819),
  (820,c_820),
  (821,c_821),
  (822,c_822),
  (823,c_823),
  (824,c_824),
  (825,c_825),
  (826,c_826),
  (827,c_827),
  (828,c_828),
  (829,c_829),
  (830,c_830),
  (831,c_831),
  (832,c_832),
  (833,c_833),
  (834,c_834),
  (835,c_835),
  (836,c_836),
  (837,c_837),
  (838,c_838),
  (839,c_839),
  (840,c_840),
  (841,c_841),
  (842,c_842),
  (843,c_843),
  (844,c_844),
  (845,c_845),
  (846,c_846),
  (847,c_847),
  (848,c_848),
  (849,c_849),
  (850,c_850),
  (851,c_851),
  (852,c_852),
  (853,c_853),
  (854,c_854),
  (855,c_855),
  (856,c_856),
  (857,c_857),
  (858,c_858),
  (859,c_859)
]

set_option maxRecDepth 4000 in
theorem covShard06_ok : checkCycleCoverageShard 9062 genuineAdjTree allCyclesTree covShard06 = true := by decide +kernel
theorem covShard06_keys : covShard06.map Prod.fst = List.range' 655 205 := by decide +kernel
end HGM.Lorentzian.PoincareCertificates
