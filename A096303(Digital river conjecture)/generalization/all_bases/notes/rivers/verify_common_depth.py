"""Fixed scalar bounds for CommonDepth. All intervals are unbounded in b.
Run verify_divisor_envelope.py in ../comparison for the two Poisson integrals.
"""
from fractions import Fraction as Q
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/"comparison"))
from verify_crossing_potential import log_bounds
from verify_divisor_envelope import PI, ROOT

B = 2**27
L = 28
Y = Q(1,56)


def upstream():
    assert Q(".6931") < log_bounds(Q(2))[0] < log_bounds(Q(2))[1] < Q(".6932")
    assert log_bounds(Q(9,7))[0] > Q(1,4)
    assert 4*log_bounds(Q(21))[1]+3+4 < 28*Q(".6931")
    assert 2*28*(Q(3,4)*28)**2/B < Q(".000185")
    assert 5*28*(Q(3,4)*28)/B < Q(".000022")
    # Initial counts and subsequent growth.
    assert (27*Q(".694")+Q(".5"))/log_bounds(Q(3,2))[0]+3 < 2*L
    assert 27*Q(".694")/log_bounds(Q(7,6))[0]+9 < 5*L
    assert Q(4,56*L)+Q(57,56)*Q(".694")+Q(".0004")/L < Q(".75")
    # Replace the last count by its upper majorant at z=1.
    err = Q(2*4+20,B)
    for rotated,last,wmax,gmax in [(False,Q(".000185"),".00022",".00043"),
                                   (True,Q(".000022"),".00008",".00012")]:
        tau = Q(4,B)+(Q("2.05") if rotated else Q("1.05"))*last
        loss = Q(16,B)+Q("1.1025")*last+tau
        w = tau+2*err+Q(3*L**2+44,B)
        g = loss+4*err+Q(34,B)
        if not rotated:
            w += Q(18*9,B)
            g += Q(9*9+2*L+20,B)
        assert w<Q(wmax) and g<Q(gmax)
        print("Return reserves",rotated,-(-w*10**9//1),-(-g*10**9//1))
    assert 2*Q(".000185") < Q(".01")
    assert Q(".00043")<Y


def fast():
    h=Q(".0015")
    def LW(scale):
        return Q("1.5")+log_bounds(1/(PI*scale))[1]
    u=Q(1,5000)
    v=Q(1,24000)
    U=u/3+LW(h)*LW(u)/(PI**2*ROOT)
    V=Q(B,B-1)*(1/h-1)*(2*v/3+LW(v)/(PI*ROOT))
    V2=(Q(B,B-1)*(1/h-1))**2/(12*B)
    Z=(Q(".5")+V/(3*(1-V)))*V2
    X=Q(".00137")
    assert U<Q(".0006") and V<Q(".21") and Z<Q(".000163")
    assert 2*U+Z<X
    E=X+(10+log_bounds(Q(B))[1])/B
    assert h+Z+Q(B,B-1)*X+E/(1-E)<Q(".0045")
    # A full period with X=ell/4 in RewardShift.
    r=Q(B,B-1)/262
    # Multiply terms proportional to 1/P by P.
    assert Q(B,4*(B-1))+262*r*r/(6*(1-r))+Q(".251")<Q(".6")
    assert Q(1,4*262)+(10+log_bounds(Q(B))[1])/B<Q(".001")
    assert 1/(1-Q(".001"))/4 < Q(".251")


def deviation(x):
    return Q(x,ROOT)*(log_bounds(Q(ROOT,x))[1]+Q("1.845"))/PI+Q(2*x,B)


def location():
    a=Q("34.6")
    assert 1/(2*a)+Q(18,B)<Q(".0145")
    assert Q(1,90)+Q(18,B)<Q(".01112")
    assert Q("1.81")+Q(1,30)<Q("1.845")
    assert deviation(45) < Q(".0092")
    assert deviation(262) < Q(".0406")
    for x in [45,262]:
        assert deviation(x)+Q("1.31")/x+Q(".00001")<Q(".046")
        assert deviation(x)+Q("2.3")/x+Q(".00001")<Q(".075")
    assert Q(30,B)<Q(".00001")
    assert Q("1.26")+Q(".046")+Q("1.5")<3
    assert Q("3.16")+Q(".075")+Q("1.5")<Q("4.8")
    assert Q("1.5005")+Q(".25")+Q(3,180)-Q(".5")<Q("1.31")
    assert Q("2.4005")+Q(".25")+Q("4.8")/180-Q(".5")<Q("2.3")
    assert 1+Q(1,34)+Q(18,B)<Q("1.1")
    u,v=Q(".581"),Q(".582")
    lo,hi=u-log_bounds(1+u)[1],v-log_bounds(1+v)[0]
    fac=1+1/v
    def rad(j):
        return max(1/(fac**j-1),(1-lo)/((1+u)*fac**(j-1)-1))
    assert rad(4)+rad(8)+Q(".092") < lo and rad(4)<Q(".1")
    assert (hi+Q(".092"))*Q("1.15")/4<Q(".062")
    assert Q(".5")-Q(".15")>Q(".25")
    assert Q(".031408")+Q(".046")<Q(".078")
    assert Q(".0163")-Q(".046")-Q(".00012")>Q("-.031")
    assert Q(".5")+Q(".078")+Q(".075")<Q(".66")
    x=Q(".938")
    for level in [".44",".20",".08"]:
        x=log_bounds(1+x/Q("1.66"))[0]
        assert x>Q(level)
        x-=Q(".062")
    x=Q(1)
    for _ in range(5):
        x=sum(max(Q(0),min(x,b)-a)*weight for a,b,weight in [
            (0,Q(".08"),Q(3,4)),(Q(".08"),Q(".20"),Q(2,3)),
            (Q(".20"),Q(".44"),Q(".5")),(Q(".44"),1,Q(1,3))
        ])-Q(".00001")
    assert x>Q(".062")+Q(".016")
    assert (Q(6,19)-Q(".00001"))*Q(6,19)-Q(".00001")>Q(".09")


def integer_transfer():
    assert Q(2*4+20,B) < Q(".00001")
    assert Q("3.4")*ROOT/4 > 1500
    assert Q("1.10")*3000/2997 < Q("1.102")
    assert (2*4+6)**2+Q("1.1")*(2*4+7) < 240
    rate = Q("1.102")*2/Q("3.4")
    r = rate/ROOT+Q(480,B)
    gap = r+Q(3*240+2*4+12,B)
    assert 4*r < Q(".003") and gap < Q(".001")
    assert Q("3.4")+Q(B,B-1)*5*rate < Q("6.65")
    assert Q(B,B-1)*(5*480+3*240+2*4+12)+2 < 3300
    assert Q("6.65")/ROOT+Q(3300,B)<Q(".00060")
    assert Q(".078")+Q(".003")+Q(3,B)<Q(".16")
    assert Q(".032")+Q(".003")+Q(3,B)<Q(".07")
    assert Q(".575")+Q(".078") < 1
    assert (Q(3)+Q(".575")+Q(".078"))*Q(B,B-1)<4
    assert Q(".078")+Q(".01510")+Q(20,B)<Q(".18")
    assert Q(".062")/24+Q(2*28+20,B)<Q(".01")
    # Direct comparison with the original field.
    assert Q("1.2")+Q(".501")+Q("5.2")/(2*262)<Q("1.73")
    assert Q("5.73")/(2*262) < Q(".011")
    assert Q(1,6)+Q(".011")+Q(9*9+10,B)<Q(".179")
    assert Q(1,4*262)+Q("5.2")/(4*262**2)+Q(4*9+1+2*9*9,B)<Q(".05")


def rotated_weight():
    q,j=2**21,8192
    assert Q(".0236")*B>q
    assert Q(3*L**2+3,1)/(Q(".0236")*B)<Q(".002")
    assert (Q(".0304")+Q(".062")/24)/Q(".94")<Q(".036")
    assert Q(".0304")/Q(".94")<Q(".0324")
    assert log_bounds(1/(Q(1,B)+Q(".036")))[0]+Q(".6931")>4
    assert log_bounds(1/(Q(1,B)+Q(".0324")))[0]+Q(".6931")>Q("4.1")
    assert 1/Q(".036")*(Q(".70")*L)/(Q(".70")*L+1)>log_bounds(Q(q))[1]+4
    # The two affine inequalities in AutomaticWeight.
    lo,hi=log_bounds(Q(j))
    lower=sum(Q(1,i) for i in range(1,17))+log_bounds(Q(j+1,17))[0]
    upper=sum(Q(1,i) for i in range(1,9))+log_bounds(Q(2*j+1,17))[1]
    assert lower>hi+Q(".54") and upper<lo+Q(".579")
    a=1+lo-Q(j,q)*(4+log_bounds(Q(q,j))[1])
    assert 1-Q(2,q)>Q(".976")
    assert (Q(".38")-Q(10,q))*(1+lower)/Q("1.388")-Q(2*j,q)>1
    for mu in [Q(0),Q(1)]:
        v=Q(".694")*(mu+Q(2*j,q))/(1+lower)+Q("4.5")/q
        d=Q(".6615")+5*mu/8-Q("2.02")/q
        assert (a+mu)/(1+upper)-v>Q(".941")+Q(".028")*mu
        assert (a+mu+(lower-1)*d)/(2*upper)-v>Q(".814")+Q(".264")*mu
    for x,y,ends in [(".941",".028",(0,".55")),(".814",".264",(".55",1))]:
        for mu in map(Q,ends):
            e=Q(x)+Q(y)*mu
            assert Q(".7")*L*(e-Q(".94"))-Q(".7")>Q(".94")*(mu+Q(".002")-e)
    assert Q(".75")*Q(".94")>Q(".694")
    assert (Q(".94")+Q(1,L))*(Q(".75")*L-4)>Q(".694")*L-3
    factor=Q(".694")*L/(Q(".694")*L-Q("4.1"))+1/(Q(".94")*L)
    assert factor<Q("1.5")
    for w,d,ec,eta in [(".0304",".0092",".002",".01510"),(".0236",".0406",".046",".01172")]:
        G=Q(".5163")-Q(d)-Q(ec)-Q(eta)-Q(".0045")-Q(".00012")
        assert 2*Q(eta)+Q(".00008")<=Q(w)
        cost=Q(w)/(Q(".94")+Q(1,L))*(Q(".694")*L-Q("4.1"))
        print("Rotated margin in millionths", (G-cost)*10**6//1)
        assert cost<G


def direct_weight():
    q,j=10000,123
    sigma=Q(".88")
    H=sum(1/Q(i) for i in range(1,j+1))
    assert (1+log_bounds(Q(j))[0]-Q(j,q)*(Q("5.92")+log_bounds(Q(q,j))[1]))/(1+H)-Q("2.5")/q>sigma
    assert Q(".00022")*B>q
    assert (Q("5.73")/262+Q(".00022")+Q(".181")/36)/sigma<Q(".036")
    assert 1/Q(".036")>log_bounds(Q(q))[1]+4
    assert sigma*Q("1.125")>Q(".694")
    assert sigma*(Q("1.125")*L-Q("5.5")) > Q(".694")*L-3
    for p in (262,6100):
        w=(Q("5.73")/p+Q(".00022"))/sigma
        lo,hi=log_bounds(1+B*w)
        assert 2*lo>28*Q(".694")
        need=w*hi+Q("3.465")/p+Q(".00043")
        print("Direct charge in millionths",p,-(-need*10**6//1))
        assert need<Q(7,16)-deviation(p)
        if p==6100:
            assert need<Y


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    upstream()
    fast()
    location()
    integer_transfer()
    rotated_weight()
    direct_weight()
    print("All scalar bounds for the common depth passed.")
