include "reccy6.dfy"




lemma CLONING_PRESERVES_OWNERSHIP(k : Object, v : Object, l : Object, w : Object, m : Klon)
 decreases k.AMFO

requires clonePreconds(k,v,l,w,m)
//   requires k.Ready()
//   requires v.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(k)
//   requires v == m.m[k]
//   requires klonLine(k,v,m)
//
//   requires l.Ready()
//   requires w.Ready()
//   requires klonCalid(m)
//   requires m.objectInKlon(l)
//   requires w == m.m[l]
//   requires klonLine(l,w,m)

requires inside(k,l)
 ensures (v.AMFO >= k.AMFB)  //grrrr…
 ensures (w.AMFO >= l.AMFB)
// ensures inside(v,w)

 ensures || (k == m.o)
         || (inside(v,w))
  {
    assert inside(k,l);

    if (outside(k,m.o) && outside(l,m.o))
      {
        CLONE_OUTSIDE1(k,v,l,w,m);
        assert inside(v,w);
        return;
      }

    if ((k == m.o) && (outside(l,m.o)))
      {
        CLONE_PIVOUT2(k,v,l,w,m);
        assert (v == m.c);
        // assert inside(v,w);
        assert outside(w,m.c);
        return;
      }

    if (strictlyInside(k,m.o) && outside(l,m.o))
      {
        CLONE_INOUT3(k,v,l,w,m);
        assert strictlyInside(v,m.c);
        assert outside(w,m.c);
        return;
      }

    if (k == l)
      {
        CLONE_EQ4(k,v,l,w,m);
        assert v == w;
        assert inside(v,w);
        return;
      }

    if (inside(l,m.o))
      {
        CLONING_II456(k,v,l,w,m);
        assert inside(v,w);
        assert inside(w,m.c);
        return;
      }

  // if (cccc)
  //     {
  //       cccc(k,v,l,w,m);
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       assert cccccc;
  //       return;
  //     }


assert false;
  }
